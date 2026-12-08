module

public import MinorDecomp.Folio.GenericFolioMatched
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2c of `[KPS, Lemma 8.1]`: unmatched-branch assembly, clique assembly, and `gfBuildMod`

This file completes Phase 2 of `[KPS, Lemma 8.1]` on top of `MinorDecomp.Folio.GenericFolioMatched`,
verifying `gfAssembleUnmatched`, `gfAssembleClique`, and the deterministic Phase 2 module
`gfBuildMod`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

private lemma unm_filter_len {K k : ℕ} {matched slot1 : List ℕ}
    (hk : k ≤ K) (hslot_len : slot1.length = K) (hnd : (slot1.take k).Nodup)
    (hlt : ∀ x ∈ slot1.take k, x < K)
    (hiff : ∀ t < K, matched.getD t 0 = 0 ↔ t ∉ slot1.take k) :
    ((List.range K).filter fun t => matched.getD t 0 == 0).length = K - k := by
  have hnd_f : ((List.range K).filter fun t => matched.getD t 0 == 0).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd_f]
  have hset : ((List.range K).filter fun t => matched.getD t 0 == 0).toFinset =
      Finset.range K \ (slot1.take k).toFinset := by
    ext t
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
      Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨ht, hm⟩; exact ⟨ht, (hiff t ht).mp hm⟩
    · rintro ⟨ht, hnot⟩; exact ⟨ht, (hiff t ht).mpr hnot⟩
  rw [hset, Finset.card_sdiff_of_subset (fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))),
    Finset.card_range, List.toFinset_card_of_nodup hnd, List.length_take_of_le (by wr_omega)]

private def assmUnmInv (n k K : ℕ) (vL teL : ℕ → List ℕ)
    (matched slot1 cVOffFull cVBufFull cTOffFull cTBufFull : List ℕ)
    (cVLs0 cTLs0 : List (List ℕ)) (t : ℕ)
    (slotArr cVOffArr cVBufArr cTOffArr cTBufArr : List ℕ) (slot cvPos ctPos : ℕ) : Prop :=
  let unmT := (List.range t).filter fun i => matched.getD i 0 == 0
  let cVLs := cVLs0 ++ unmT.map vL
  let cTLs := cTLs0 ++ unmT.map teL
  t ≤ K ∧ slot = k + unmT.length ∧ slot ≤ K ∧
  cvPos = cVLs.flatten.length ∧ ctPos = cTLs.flatten.length ∧
  slotArr = slot1.take k ++ unmT ++ slot1.drop slot ∧
  cVOffArr = listOffsets cVLs ++ cVOffFull.drop slot ∧
  cVBufArr = cVLs.flatten ++ cVBufFull.drop cvPos ∧
  cTOffArr = listOffsets cTLs ++ cTOffFull.drop slot ∧
  cTBufArr = cTLs.flatten ++ cTBufFull.drop ctPos ∧
  cvPos ≤ n ∧ ctPos ≤ cvPos

set_option maxHeartbeats 800000 in
theorem gfAssembleUnmatched_meets {w : ℕ} {p : Program} {f copySliceP : ℕ}
    (hp : p.procs[f]? = some (gfAssembleUnmatched copySliceP))
    (hcopy : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((gfAssembleUnmatchedSpec w).withCost fun x _ =>
      gfAssembleUnmatchedCost x.1 x.2.2.1) := by
  sep_enter ⟨n, k, K, vL, teL, vTail, teTail, matched, slot1, cVLs0, cTLs0⟩
    with hk_le hmatched_len hslot1_len hcVLs0_len hcTLs0_len hcVOffT_len hcVBufT_len
      hcTOffT_len hcTBufT_len hslot_nd hslot_lt hmatched_0 hte_le_v hsum_le hct0_le hn_w hK_w hw1
  wr_set unmAll := (List.range K).filter fun t => matched.getD t 0 == 0
  have hunmAll_len : unmAll.length = K - k :=
    unm_filter_len hk_le hslot1_len hslot_nd hslot_lt hmatched_0
  wr_set cVOffFull := listOffsets cVLs0 ++ cVOffTail
  wr_set cVBufFull := cVLs0.flatten ++ cVBufTail
  wr_set cTOffFull := listOffsets cTLs0 ++ cTOffTail
  wr_set cTBufFull := cTLs0.flatten ++ cTBufTail
  have hcVOffFull_len : cVOffFull.length = K + 1 := by
    simp [cVOffFull, length_listOffsets, hcVLs0_len, hcVOffT_len]; wr_omega
  have hcTOffFull_len : cTOffFull.length = K + 1 := by
    simp [cTOffFull, length_listOffsets, hcTLs0_len, hcTOffT_len]; wr_omega
  have hcVBufFull_len : cVBufFull.length = n := by
    change (cVLs0.flatten ++ cVBufTail).length = n
    rw [List.length_append, hcVBufT_len]; wr_omega
  have hcTBufFull_len : cTBufFull.length = n := by
    change (cTLs0.flatten ++ cTBufTail).length = n
    rw [List.length_append, hcTBufT_len]; wr_omega
  have hvOff_len := length_offsets K vL
  have hteOff_len := length_offsets K teL
  have hvBuf_len := length_targets K vL
  have hteBuf_len := length_targets K teL
  sep_step -- slot := k
  sep_for (fun t (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let slotArr := st.1; let cVOffArr := st.2.1; let cVBufArr := st.2.2.1
    let cTOffArr := st.2.2.2.1; let cTBufArr := st.2.2.2.2.1
    let cvPos := st.2.2.2.2.2.1; let ctPos := st.2.2.2.2.2.2.1; let slot := st.2.2.2.2.2.2.2.1
    let vLo0 := st.2.2.2.2.2.2.2.2.1; let vLen0 := st.2.2.2.2.2.2.2.2.2.1
    let x0 := st.2.2.2.2.2.2.2.2.2.2.1; let tLo0 := st.2.2.2.2.2.2.2.2.2.2.2.1
    let tLen0 := st.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨[k, K, vOffA, vBufA, teOffA, teBufA, matchedA, slotA,
      cVOffA, cVBufA, cTOffA, cTBufA, cvPos, ctPos, slot, t, vLo0, vLen0, x0, tLo0, tLen0],
     assmUnmInv n k K vL teL matched slot1 cVOffFull cVBufFull cTOffFull cTBufFull cVLs0 cTLs0 t
       slotArr cVOffArr cVBufArr cTOffArr cTBufArr slot cvPos ctPos,
     55 * (n - cvPos) + 120 * (K - t) + 30,
     [Assn.list vOffA (offsets K vL),
      Assn.list vBufA (targets K vL ++ vTail),
      Assn.list teOffA (offsets K teL),
      Assn.list teBufA (targets K teL ++ teTail),
      Assn.list matchedA matched,
      Assn.list slotA slotArr,
      Assn.list cVOffA cVOffArr,
      Assn.list cVBufA cVBufArr,
      Assn.list cTOffA cTOffArr,
      Assn.list cTBufA cTBufArr]⟩) with ⟨slotArr, cVOffArr, cVBufArr, cTOffArr, cTBufArr,
        cvPos, ctPos, slot, t_vLo, t_vLen, t_x, t_tLo, t_tLen⟩
  · dsimp only
    rcases hinv with ⟨_, hslot_eq, hslot_le, hcvPos_eq, hctPos_eq, hslotArr_eq,
      hcVOffArr_eq, hcVBufArr_eq, hcTOffArr_eq, hcTBufArr_eq, hcv_le, hct_le⟩
    wr_set unmT := (List.range t).filter fun i => matched.getD i 0 == 0
    wr_set cVLs := cVLs0 ++ unmT.map vL
    wr_set cTLs := cTLs0 ++ unmT.map teL
    have hcVLs_len : cVLs.length = slot := by simp [cVLs, hcVLs0_len, hslot_eq]
    have hcTLs_len : cTLs.length = slot := by simp [cTLs, hcTLs0_len, hslot_eq]
    have hsub_next : ((List.range (t + 1)).filter fun i => matched.getD i 0 == 0).Sublist unmAll :=
      (list_range_sublist_of_le (show t + 1 ≤ K by wr_omega)).filter _
    sep_step -- if mem[matched + t] == 0
    · -- `matched[t] = 0`: append branch `t`!
      have hm0 : (matched.getD t 0 == 0) = true := by
        rw [List.getD_eq_getElem matched 0 (by wr_omega)]; exact beq_iff_eq.mpr hcond
      have hunm_succ : (List.range (t + 1)).filter (fun i => matched.getD i 0 == 0) = unmT ++ [t] := by
        rw [List.range_succ, List.filter_append, List.filter_cons, hm0, List.filter_nil]; rfl
      have hslot_lt_K : slot < K := by
        have hle := hsub_next.length_le; rw [hunm_succ, List.length_append, List.length_singleton] at hle
        wr_omega
      have hcv_next_le : cvPos + (vL t).length ≤ n := by
        have hsum_sub := List.Sublist.sum_le_sum (hsub_next.map fun i => (vL i).length) (fun _ _ => Nat.zero_le _)
        rw [hunm_succ, List.map_append, List.sum_append] at hsum_sub
        have hfl : cVLs.flatten.length = cVLs0.flatten.length + (unmT.map fun i => (vL i).length).sum := by
          simp [cVLs, List.length_flatten, List.map_map, Function.comp_def]
        simp only [List.map_singleton, List.sum_singleton] at hsum_sub
        wr_omega
      have hte_t_le : (teL t).length ≤ (vL t).length := hte_le_v t hhi
      have hct_next_le : ctPos + (teL t).length ≤ cvPos + (vL t).length := by wr_omega
      have hslotArr_len : slotArr.length = K := by
        rw [hslotArr_eq, List.length_append, List.length_append, List.length_take_of_le (by wr_omega),
          List.length_drop, hslot1_len]; wr_omega
      have hcVOffArr_len : cVOffArr.length = K + 1 := by
        rw [hcVOffArr_eq, List.length_append, length_listOffsets, hcVLs_len, List.length_drop, hcVOffFull_len]; wr_omega
      have hcTOffArr_len : cTOffArr.length = K + 1 := by
        rw [hcTOffArr_eq, List.length_append, length_listOffsets, hcTLs_len, List.length_drop, hcTOffFull_len]; wr_omega
      have hcVBufArr_len : cVBufArr.length = n := by
        rw [hcVBufArr_eq, List.length_append, List.length_drop, hcVBufFull_len]; wr_omega
      have hcTBufArr_len : cTBufArr.length = n := by
        rw [hcTBufArr_eq, List.length_append, List.length_drop, hcTBufFull_len]; wr_omega
      have hvO0 : (offsets K vL)[t]'(by wr_omega) = start vL t := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD vL (by wr_omega)]
      have hvO1 : (offsets K vL)[t + 1]'(by wr_omega) = start vL t + (vL t).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD vL (by wr_omega), start_succ]
      have hteO0 : (offsets K teL)[t]'(by wr_omega) = start teL t := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD teL (by wr_omega)]
      have hteO1 : (offsets K teL)[t + 1]'(by wr_omega) = start teL t + (teL t).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD teL (by wr_omega), start_succ]
      have hv_sm := start_mono vL (show t + 1 ≤ K by wr_omega)
      have hv_ss := start_succ vL t
      have hte_sm := start_mono teL (show t + 1 ≤ K by wr_omega)
      have hte_ss := start_succ teL t
      sep_step -- mem[cVOff + slot] := cvPos
      sep_step -- mem[cTOff + slot] := ctPos
      sep_step -- mem[slotToT + slot] := t
      sep_step -- vLo := mem[vOff + t]
      have hvLo_r : vLo = start vL t := by rwa [← hvO0]
      subst hvLo_r
      sep_step -- vLen := mem[vOff + t + 1] - vLo
      have hvLen_r : vLen = (vL t).length := by rw [hvO1] at hvLen; wr_omega
      subst hvLen_r
      sep_step from (targets K vL ++ vTail, cVBufArr, start vL t, cvPos, (vL t).length)
      sep_step -- cvPos := cvPos + vLen
      sep_step -- tLo := mem[teOff + t]
      have htLo_r : tLo = start teL t := by rwa [← hteO0]
      subst htLo_r
      sep_step -- tLen := mem[teOff + t + 1] - tLo
      have htLen_r : tLen = (teL t).length := by rw [hteO1] at htLen; wr_omega
      subst htLen_r
      sep_step from (targets K teL ++ teTail, cTBufArr, start teL t, ctPos, (teL t).length)
      sep_step -- ctPos := ctPos + tLen
      sep_step -- slot := slot + 1
      -- Prove `assmUnmInv` at `t + 1`
      have hslice_v : ((targets K vL ++ vTail).drop (start vL t)).take (vL t).length = vL t := by
        rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by
          rw [List.length_drop, hvBuf_len]; wr_omega)]
        exact List.ext_getElem (by rw [List.length_take, List.length_drop, hvBuf_len]; wr_omega) fun j hj1 hj2 => by
          rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
            targets_getD hhi hj2, List.getD_eq_getElem _ _ hj2]
      have hslice_e : ((targets K teL ++ teTail).drop (start teL t)).take (teL t).length = teL t := by
        rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by
          rw [List.length_drop, hteBuf_len]; wr_omega)]
        exact List.ext_getElem (by rw [List.length_take, List.length_drop, hteBuf_len]; wr_omega) fun j hj1 hj2 => by
          rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
            targets_getD hhi hj2, List.getD_eq_getElem _ _ hj2]
      have hcVLs_next : cVLs0 ++ (unmT ++ [t]).map vL = cVLs ++ [vL t] := by simp [cVLs]
      have hcTLs_next : cTLs0 ++ (unmT ++ [t]).map teL = cTLs ++ [teL t] := by simp [cTLs]
      have hslot_next : slotArr.set slot t = slot1.take k ++ (unmT ++ [t]) ++ slot1.drop (slot + 1) := by
        have hdrop : slot1.drop slot = slot1[slot]'(by wr_omega) :: slot1.drop (slot + 1) :=
          List.drop_eq_getElem_cons (by wr_omega)
        have hlen1 : (slot1.take k ++ unmT).length = slot := by
          rw [List.length_append, List.length_take_of_le (by wr_omega)]; wr_omega
        rw [hslotArr_eq, hdrop, List.set_append, hlen1]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
          List.singleton_append]
      have hcVOff_next : cVOffArr.set slot cvPos = listOffsets (cVLs ++ [vL t]) ++ cVOffFull.drop (slot + 1) := by
        have hdrop : cVOffFull.drop slot = cVOffFull[slot]'(by wr_omega) :: cVOffFull.drop (slot + 1) :=
          List.drop_eq_getElem_cons (by wr_omega)
        rw [hcVOffArr_eq, hdrop, List.set_append, length_listOffsets, hcVLs_len, hcvPos_eq,
          listOffsets_append_singleton]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
          List.singleton_append]
      have hcTOff_next : cTOffArr.set slot ctPos = listOffsets (cTLs ++ [teL t]) ++ cTOffFull.drop (slot + 1) := by
        have hdrop : cTOffFull.drop slot = cTOffFull[slot]'(by wr_omega) :: cTOffFull.drop (slot + 1) :=
          List.drop_eq_getElem_cons (by wr_omega)
        rw [hcTOffArr_eq, hdrop, List.set_append, length_listOffsets, hcTLs_len, hctPos_eq,
          listOffsets_append_singleton]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
          List.singleton_append]
      have hcVBuf_next :
          cVBufArr.take cvPos ++ (((targets K vL ++ vTail).drop (start vL t)).take (vL t).length ++
            cVBufArr.drop (cvPos + (vL t).length)) =
          (cVLs ++ [vL t]).flatten ++ cVBufFull.drop (cvPos + (vL t).length) := by
        have h1 := copySlice_append_drop (A := targets K vL ++ vTail) (base := cVBufFull)
          (pref := cVLs.flatten) (i := start vL t) (m := (vL t).length) (by wr_omega)
        rw [hslice_v] at h1
        rw [hslice_v, hcVBufArr_eq, hcvPos_eq, h1]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
      have hcTBuf_next :
          cTBufArr.take ctPos ++ (((targets K teL ++ teTail).drop (start teL t)).take (teL t).length ++
            cTBufArr.drop (ctPos + (teL t).length)) =
          (cTLs ++ [teL t]).flatten ++ cTBufFull.drop (ctPos + (teL t).length) := by
        have h1 := copySlice_append_drop (A := targets K teL ++ teTail) (base := cTBufFull)
          (pref := cTLs.flatten) (i := start teL t) (m := (teL t).length) (by wr_omega)
        rw [hslice_e] at h1
        rw [hslice_e, hcTBufArr_eq, hctPos_eq, h1]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
      have hcv1_eq : cvPos_1 = cvPos + (vL t).length := by assumption
      have hct1_eq : ctPos_1 = ctPos + (teL t).length := by assumption
      unfold assmUnmInv
      dsimp only
      rw [hunm_succ, hcVLs_next, hcTLs_next, hcv1_eq, hct1_eq]
      refine ⟨by wr_omega, by simp; wr_omega, by wr_omega,
        by rw [List.flatten_append, List.flatten_singleton, List.length_append, hcvPos_eq],
        by rw [List.flatten_append, List.flatten_singleton, List.length_append, hctPos_eq],
        hslot_next, hcVOff_next, hcVBuf_next, hcTOff_next, hcTBuf_next, hcv_next_le, hct_next_le⟩
    · -- `matched[t] ≠ 0`: unchanged
      have hmne : (matched.getD t 0 == 0) = false := by
        rw [List.getD_eq_getElem matched 0 (by wr_omega), beq_eq_false_iff_ne]; exact hcond
      have hunm_succ : (List.range (t + 1)).filter (fun i => matched.getD i 0 == 0) = unmT := by
        rw [List.range_succ, List.filter_append, List.filter_cons, hmne]
        simp [unmT]
      sep_run
      unfold assmUnmInv; dsimp only; rw [hunm_succ]
      exact ⟨by wr_omega, hslot_eq, hslot_le, hcvPos_eq, hctPos_eq, hslotArr_eq,
        hcVOffArr_eq, hcVBufArr_eq, hcTOffArr_eq, hcTBufArr_eq, hcv_le, hct_le⟩
  · -- Loop exit: write `cVOff[K] := cvPos; cTOff[K] := ctPos; return 0`
    rcases hinv with ⟨_, hslot_eq, hslot_le, hcvPos_eq, hctPos_eq, hslotArr_eq,
      hcVOffArr_eq, hcVBufArr_eq, hcTOffArr_eq, hcTBufArr_eq, hcv_le, hct_le⟩
    wr_set cVLs := cVLs0 ++ unmAll.map vL
    wr_set cTLs := cTLs0 ++ unmAll.map teL
    have hslot_K : slot = K := by change slot = k + unmAll.length at hslot_eq; wr_omega
    have hcVLs_len : cVLs.length = K := by simp [cVLs, hcVLs0_len, hunmAll_len]; wr_omega
    have hcTLs_len : cTLs.length = K := by simp [cTLs, hcTLs0_len, hunmAll_len]; wr_omega
    have hcVOffArr_len : cVOffArr.length = K + 1 := by
      rw [hcVOffArr_eq, List.length_append, length_listOffsets, hcVLs_len, List.length_drop, hcVOffFull_len]; wr_omega
    have hcTOffArr_len : cTOffArr.length = K + 1 := by
      rw [hcTOffArr_eq, List.length_append, length_listOffsets, hcTLs_len, List.length_drop, hcTOffFull_len]; wr_omega
    sep_step; sep_step
    obtain ⟨cVFn, hcVFn⟩ : ∃ f : ℕ → List ℕ, f = fun i => cVLs.getD i [] := ⟨_, rfl⟩
    obtain ⟨cTFn, hcTFn⟩ : ∃ f : ℕ → List ℕ, f = fun i => cTLs.getD i [] := ⟨_, rfl⟩
    have hcVFn_at : ∀ i < K, cVFn i = cVLs.getD i [] := fun i _ => by rw [hcVFn]
    have hcTFn_at : ∀ i < K, cTFn i = cTLs.getD i [] := fun i _ => by rw [hcTFn]
    have hstartV : start cVFn K = cVLs.flatten.length := by
      rw [hcVFn, ← hcVLs_len, start_getD_eq_flatten_len cVLs cVLs.length (le_refl _), List.take_length]
    have hstartT : start cTFn K = cTLs.flatten.length := by
      rw [hcTFn, ← hcTLs_len, start_getD_eq_flatten_len cTLs cTLs.length (le_refl _), List.take_length]
    have hslot_fin : slotArr = slot1.take k ++ unmAll := by
      rw [hslotArr_eq, hslot_K, List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    have hcVOff_fin : cVOffArr.set K cvPos = offsets K cVFn := by
      have hdrop : cVOffFull.drop K = [cVOffFull[K]'(by wr_omega)] := by
        rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_of_le (by wr_omega)]
      rw [hcVOffArr_eq, hslot_K, hdrop, List.set_append, length_listOffsets, hcVLs_len, hcvPos_eq]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [hcVFn, ← hcVLs_len, offsets_getD_eq_listOffsets cVLs]
    have hcTOff_fin : cTOffArr.set K ctPos = offsets K cTFn := by
      have hdrop : cTOffFull.drop K = [cTOffFull[K]'(by wr_omega)] := by
        rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_of_le (by wr_omega)]
      rw [hcTOffArr_eq, hslot_K, hdrop, List.set_append, length_listOffsets, hcTLs_len, hctPos_eq]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [hcTFn, ← hcTLs_len, offsets_getD_eq_listOffsets cTLs]
    have hcVBuf_fin : cVBufArr = targets K cVFn ++ cVBufFull.drop cvPos := by
      rw [hcVBufArr_eq, hcVFn, ← hcVLs_len, targets_getD_eq_flatten cVLs cVLs.length (le_refl _), List.take_length]
    have hcTBuf_fin : cTBufArr = targets K cTFn ++ cTBufFull.drop ctPos := by
      rw [hcTBufArr_eq, hcTFn, ← hcTLs_len, targets_getD_eq_flatten cTLs cTLs.length (le_refl _), List.take_length]
    sep_apply (congrArg (Assn.list slotA) hslot_fin)
    sep_apply (congrArg (Assn.list cVOffA) hcVOff_fin)
    sep_apply (congrArg (Assn.list cTOffA) hcTOff_fin)
    sep_apply (congrArg (Assn.list cVBufA) hcVBuf_fin)
    sep_apply (congrArg (Assn.list cTBufA) hcTBuf_fin)
    refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    dsimp only [gfAssembleUnmatchedSpec, Spec.withCost]
    sep_exists vOffA, vBufA, teOffA, teBufA, matchedA, slotA, cVOffA, cVBufA, cTOffA, cTBufA,
      cVFn, cTFn, cVBufFull.drop cvPos, cTBufFull.drop ctPos
    · change cTLs.flatten.length ≤ n; wr_omega
    · simp [hcVBufFull_len, hcvPos_eq, cVLs, unmAll]
    · simp [hcTBufFull_len, hctPos_eq, cTLs, unmAll]
  · unfold gfAssembleUnmatchedCost; push_cast; wr_omega
  · unfold assmUnmInv
    refine ⟨Nat.zero_le _, by simp, hk_le, by simp, by simp, by simp,
      by simp [cVOffFull, length_listOffsets, hcVLs0_len],
      by simp [cVBufFull],
      by simp [cTOffFull, length_listOffsets, hcTLs0_len],
      by simp [cTBufFull], by wr_omega, hct0_le⟩


end

end MinorDecomp
