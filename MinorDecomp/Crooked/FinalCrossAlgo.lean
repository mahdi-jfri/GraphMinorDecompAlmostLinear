module

public import MinorDecomp.Crooked.FinalMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM `finalizeCross` for Lemma 12.1
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 3: `finalizeCross` and `finalizeTx` -/

/-- Crossing-half thinning when `totalVisits slices = 1` at unique length-2 slice `idx` and both
single restrictions fail: picks the half crossed by at least `q - 1` other chords and writes `q`
valid unit segment indices to `chosenPtr[0 .. q - 1]` in `O(u)` time. -/
wram_def finalizeCross (crossP : ℕ) (q, u, segsPtr, slicesPtr, pairsPtr, idx, chosenPtr) {
  lo := mem[slicesPtr + (idx + idx)]
  a := mem[pairsPtr + (idx + idx)]
  b := mem[pairsPtr + (idx + idx + 1)]
  x := mem[segsPtr + 6 * (lo + 1)]
  cntL := 0
  for j in 0 .. u {
    if j == idx {
      skip
    } else {
      c := mem[pairsPtr + (j + j)]
      d := mem[pairsPtr + (j + j + 1)]
      cr := crossP(a, x, c, d)
      if cr == 1 {
        cntL := cntL + 1
      } else {
        skip
      }
    }
  }
  if cntL < q - 1 {
    mem[chosenPtr] := lo + 1
    cnt := 1
    for j in 0 .. u {
      if cnt < q {
        if j == idx {
          skip
        } else {
          c := mem[pairsPtr + (j + j)]
          d := mem[pairsPtr + (j + j + 1)]
          cr := crossP(x, b, c, d)
          if cr == 1 {
            g := mem[slicesPtr + (j + j)]
            mem[chosenPtr + cnt] := g
            cnt := cnt + 1
          } else {
            skip
          }
        }
      } else {
        skip
      }
    }
  } else {
    mem[chosenPtr] := lo
    cnt := 1
    for j in 0 .. u {
      if cnt < q {
        if j == idx {
          skip
        } else {
          c := mem[pairsPtr + (j + j)]
          d := mem[pairsPtr + (j + j + 1)]
          cr := crossP(a, x, c, d)
          if cr == 1 {
            g := mem[slicesPtr + (j + j)]
            mem[chosenPtr + cnt] := g
            cnt := cnt + 1
          } else {
            skip
          }
        }
      } else {
        skip
      }
    }
  }
  return 0
}

structure FinalizeCrossInput where
  S : Society
  q : ℕ
  Ps : List Path
  F : TrimmedSegFamily S (2 * q - 2) Ps
  segs : List PathSeg
  chainBase : Fin (2 * q - 2) → ℕ
  slices : List (ℕ × ℕ)
  idx : ℕ
  initChosen : List ℕ

def finalizeCrossSpec (w : ℕ) : Spec FinalizeCrossInput where
  pre := fun inp args =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (chosenPtr : ℕ),
      let u := 2 * inp.q - 2
      ⌜args = [inp.q, u, segsPtr, slicesPtr, pairsPtr, inp.idx, chosenPtr] ∧
        inp.S.IsValid ∧ 4 ≤ inp.q ∧
        inp.Ps.length = u ∧
        (∀ k (hk : k < inp.Ps.length), (inp.Ps[k]'hk).verts.length = (inp.Ps[k]'hk).edges.length + 1) ∧
        inp.initChosen.length = inp.q ∧
        (∀ p : Fin u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        VisitInv inp.S u inp.Ps inp.F inp.segs inp.chainBase inp.slices ∧
        inp.idx < u ∧
        (inp.slices.getD inp.idx (0, 0)).2 = (inp.slices.getD inp.idx (0, 0)).1 + 2 ∧
        (∀ k < u, k ≠ inp.idx →
          (inp.slices.getD k (0, 0)).2 = (inp.slices.getD k (0, 0)).1 + 1) ∧
        (¬ findCrookedSplitIdx (singleCropPairs (sliceIdxPairs inp.segs inp.slices) inp.idx
          (inp.segs.getD ((inp.slices.getD inp.idx (0, 0)).1 + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos true) < u) ∧
        (¬ findCrookedSplitIdx (singleCropPairs (sliceIdxPairs inp.segs inp.slices) inp.idx
          (inp.segs.getD ((inp.slices.getD inp.idx (0, 0)).1 + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos false) < u) ∧
        inp.segs.length < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        segsPtr + 6 * inp.segs.length < 2 ^ w ∧
        slicesPtr + 2 * u < 2 ^ w ∧
        pairsPtr + 2 * u < 2 ^ w ∧
        chosenPtr + inp.q < 2 ^ w⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list chosenPtr inp.initChosen
  post := fun inp args ret =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (chosenPtr : ℕ) (chosen : List ℕ),
      let u := 2 * inp.q - 2
      ⌜args = [inp.q, u, segsPtr, slicesPtr, pairsPtr, inp.idx, chosenPtr] ∧ ret = 0 ∧
        ChosenTxValid inp.S u inp.q inp.Ps inp.F inp.segs chosen⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list chosenPtr chosen

def finalizeCrossCost (u : ℕ) : ℕ := 600 * u + 160

set_option maxHeartbeats 600000 in
theorem finalizeCross_meets {w : ℕ} {p : Program} {f crossP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (finalizeCross crossP))
    (hcross : Meets w p crossP ((crossesPosWSpec w).withCost fun _ _ => crossesPosWCost)) :
    Meets w p f ((finalizeCrossSpec w).withCost fun inp _ => finalizeCrossCost (2 * inp.q - 2)) := by
  sep_enter inp with hS hq hPs_len hPs_pe hchlen hbase_le hbase_get hinv hidx hi_len2 hother1
    hmiss1 hmiss2 hsegsfit hnfit hsegptr hslptr hprptr hchptr
  wr_set S := inp.S; wr_set q := inp.q; wr_set u := 2 * q - 2; wr_set Ps := inp.Ps; wr_set F := inp.F
  wr_set segs := inp.segs; wr_set chainBase := inp.chainBase; wr_set slices := inp.slices; wr_set idx := inp.idx
  wr_set idxPairs := sliceIdxPairs segs slices
  have hlen : slices.length = u := hinv.1
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen, u]
  have hidx_ge2 : 2 ≤ idxPairs.length := by rw [hidx_len]; dsimp only [u]; wr_omega
  have hi_len2' : (slices[idx]'(by wr_omega)).2 = (slices[idx]'(by wr_omega)).1 + 2 := by
    rwa [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hi_len2
  have hother1' : ∀ k (hk : k < u), k ≠ idx → (slices[k]'(by wr_omega)).2 = (slices[k]'(by wr_omega)).1 + 1 := by
    intro k hk hne; have := hother1 k hk hne; rwa [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at this
  rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hmiss1 hmiss2
  rw [singleCropPairs_true_eq (by rw [show (sliceIdxPairs segs slices).length = u from hidx_len]; wr_omega)] at hmiss1
  rw [singleCropPairs_false_eq (by rw [show (sliceIdxPairs segs slices).length = u from hidx_len]; wr_omega)] at hmiss2
  have hfc := finalizeCross_chosen_valid hS hq F hPs_len hPs_pe hbase_le hbase_get hinv
    hidx hi_len2' hother1' hmiss1 hmiss2
  wr_set lo := (slices[idx]'(by wr_omega)).1
  wr_set a := (idxPairs.getD idx (0, 0)).1
  wr_set b := (idxPairs.getD idx (0, 0)).2
  wr_set x := (segs.getD (lo + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos
  have hlo1_lt : lo + 1 < segs.length := by
    obtain ⟨pi, _, _, hphi, _⟩ := hinv.2.1 idx hidx; have := hbase_le pi; wr_omega
  have hpr_fit : ∀ v ∈ pairEnds idxPairs, v < 2 ^ w :=
    fun v hv => lt_trans (hinv.2.2.2.2.1 v hv) hnfit
  have ha_get : a = (idxPairs[idx]'(by wr_omega)).1 := by
    dsimp only [a]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
  have hb_get : b = (idxPairs[idx]'(by wr_omega)).2 := by
    dsimp only [b]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
  have ha_fit : a < 2 ^ w := by
    rw [ha_get]; exact hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
  have hb_fit : b < 2 ^ w := by
    rw [hb_get]; exact hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
  have hx_fit : x < 2 ^ w := lt_trans hfc.1 hnfit
  have hflat_len : (flatSegRecs Ps segs).length = 6 * segs.length := flatSegRecs_length Ps segs
  have hpe_sl_len : (pairEnds slices).length = 2 * u := by rw [length_pairEnds, hlen]
  have hpe_pr_len : (pairEnds idxPairs).length = 2 * u := by rw [length_pairEnds, hidx_len]
  have hget_lo : (pairEnds slices)[idx + idx]'(by wr_omega) = lo := (pairEnds_getElem_pair (by wr_omega)).1
  have hget_ab := pairEnds_getElem_pair (ps := idxPairs) (k := idx) (by wr_omega)
  have hget_x : (flatSegRecs Ps segs)[6 * (lo + 1)]'(by wr_omega) = x := by
    have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := lo + 1) (r := 0) hlo1_lt (by wr_omega)
    simp only [Nat.add_zero, segRecWords, List.getElem_cons_zero] at h
    rw [h, ← List.getD_eq_getElem _ _ hlo1_lt]
  let predL (j : ℕ) : Bool :=
    decide (j ≠ idx) && crossesPos a x (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
  let predR (j : ℕ) : Bool :=
    decide (j ≠ idx) && crossesPos x b (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
  sep_step -- lo
  sep_step -- a
  sep_step -- b
  have hlo_eq : lo_1 = lo := hlo_1.trans hget_lo
  have ha_eq : a_1 = a := ha_1.trans (hget_ab.1.trans ha_get.symm)
  have hb_eq : b_1 = b := hb_1.trans (hget_ab.2.trans hb_get.symm)
  subst hlo_eq; subst ha_eq; subst hb_eq
  sep_step -- x
  have hx_eq : x_1 = x := hx_1.trans hget_x
  subst hx_eq
  sep_step -- cntL := 0
  -- Loop 1: count `cntL = ((List.range u).filter predL).length`
  sep_for (fun j (st : ℕ × ℕ × ℕ) =>
    ⟨[q, u, segsPtr, slicesPtr, pairsPtr, idx, chosenPtr, lo, a, b, x,
      ((List.range j).filter predL).length, j, st.1, st.2.1, st.2.2, 0, 0],
      j ≤ u,
      270 * (u - j) + 310 * u + 80,
      [Assn.list segsPtr (flatSegRecs Ps segs),
       Assn.list slicesPtr (pairEnds slices),
       Assn.list pairsPtr (pairEnds idxPairs),
       Assn.list chosenPtr inp.initChosen]⟩)
    with ⟨c_old, d_old, cr_old⟩
  · have hfilt_step := list_filter_range_step predL j
    have hle_j : ((List.range j).filter predL).length ≤ j :=
      (List.length_filter_le _ _).trans (by simp)
    sep_step -- if j == idx
    · sep_step -- skip
      have hpf : predL j = false := by simp [predL, hcond]
      simp [hfilt_step, hpf]
    · have hget_j := pairEnds_getElem_pair (ps := idxPairs) (k := j) (by wr_omega)
      have hc_fit : (idxPairs[j]'(by wr_omega)).1 < 2 ^ w :=
        hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
      have hd_fit : (idxPairs[j]'(by wr_omega)).2 < 2 ^ w :=
        hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
      have hpj_eq : predL j = crossesPos a x (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2 := by
        dsimp only [predL]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
        simp [hcond]
      sep_step -- c
      sep_step -- d
      sep_step from (a, x, (idxPairs[j]'(by wr_omega)).1, (idxPairs[j]'(by wr_omega)).2)
      sep_step -- if cr == 1
      · have hpt : predL j = true := by
          rw [hpj_eq]; cases h : crossesPos a x (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2
          · rw [h] at hcr; simp [hcr] at hcond_1
          · rfl
        sep_step -- cntL := cntL + 1
        · unfold crossesPosWCost; push_cast; wr_omega
        · simp [hfilt_step, hpt]
      · have hpf : predL j = false := by
          rw [hpj_eq]; cases h : crossesPos a x (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2
          · rfl
          · rw [h] at hcr; simp [hcr] at hcond_1
        sep_step -- skip
        · unfold crossesPosWCost; push_cast; wr_omega
        · simp [hfilt_step, hpf]
  · -- After counting `cntL`, branch on `cntL < q - 1`!
    wr_set leftList := (List.range u).filter predL
    wr_set rightList := (List.range u).filter predR
    have hch_pos : 0 < inp.initChosen.length := by wr_omega
    sep_step -- if cntL < q - 1
    · -- Right half wins (`leftList.length < q - 1`, so `q - 1 ≤ rightList.length`)
      have ⟨hRge, hRvalid⟩ := hfc.2.2 hcond
      sep_step -- mem[chosenPtr] := lo + 1
      sep_run -- seq_assoc + cnt := 1
      have hinit_r : Assn.list chosenPtr (inp.initChosen.set 0 (lo + 1)) =
          Assn.list chosenPtr (((lo + 1) :: (((List.range 0).filter predR).take (q - 1)).map
            fun t => (slices.getD t (0, 0)).1) ++ inp.initChosen.tail) := by
        cases hc : inp.initChosen with
        | nil => simp [hc] at hch_pos
        | cons hd tl => simp
      sep_apply hinit_r
      sep_for (fun j (st : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let pre := (lo + 1) :: (((List.range j).filter predR).take (q - 1)).map fun t => (slices.getD t (0, 0)).1
        let cntJ := 1 + (((List.range j).filter predR).take (q - 1)).length
        ⟨[q, u, segsPtr, slicesPtr, pairsPtr, idx, chosenPtr, lo, a, b, x,
          leftList.length, j, st.2.1, st.2.2.1, st.2.2.2.1, cntJ, st.2.2.2.2],
          j ≤ u ∧ cntJ + st.1.length = q,
          290 * (u - j) + 30,
          [Assn.list segsPtr (flatSegRecs Ps segs),
           Assn.list slicesPtr (pairEnds slices),
           Assn.list pairsPtr (pairEnds idxPairs),
           Assn.list chosenPtr (pre ++ st.1)]⟩)
        with ⟨pad, c2_old, d2_old, cr2_old, g2_old⟩
      · have hfilt_step := list_filter_range_step predR j
        sep_step -- if cnt < q
        · have hlt_q1 : ((List.range j).filter predR).length < q - 1 := by
            simp only [List.length_take] at hcond_1; wr_omega
          sep_step -- if j == idx
          · have hpf : predR j = false := by simp [predR, hcond_2]
            sep_apply (show Assn.list chosenPtr
                  (((lo + 1) :: (((List.range j).filter predR).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad) =
                Assn.list chosenPtr
                  (((lo + 1) :: (((List.range (j + 1)).filter predR).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad) by
              simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil])
            sep_step -- skip
            all_goals (simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil]; try wr_omega)
          · have hget_j := pairEnds_getElem_pair (ps := idxPairs) (k := j) (by wr_omega)
            have hc_fit : (idxPairs[j]'(by wr_omega)).1 < 2 ^ w :=
              hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
            have hd_fit : (idxPairs[j]'(by wr_omega)).2 < 2 ^ w :=
              hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
            have hpj_eq : predR j = crossesPos x b (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2 := by
              dsimp only [predR]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]; simp [hcond_2]
            sep_step -- c
            sep_step -- d
            sep_step from (x, b, (idxPairs[j]'(by wr_omega)).1, (idxPairs[j]'(by wr_omega)).2)
            sep_step -- if cr == 1
            · have hpt : predR j = true := by
                rw [hpj_eq]; cases h : crossesPos x b (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2
                · rw [h] at hcr; simp [hcr] at hcond_3
                · rfl
              have htake_step : (((List.range (j + 1)).filter predR).take (q - 1)) =
                  (((List.range j).filter predR).take (q - 1)) ++ [j] := by
                simp only [hfilt_step, hpt, ↓reduceIte]
                rw [List.take_append,
                  List.take_of_length_le (by wr_omega : ((List.range j).filter predR).length ≤ q - 1)]
                congr 1; simp [show 1 ≤ q - 1 - ((List.range j).filter predR).length by wr_omega]
              have hpad_pos : 0 < pad.length := by wr_omega
              have hget_sl := (pairEnds_getElem_pair (ps := slices) (k := j) (by wr_omega)).1
              sep_step -- g
              sep_step -- mem[chosenPtr + cnt] := g
              have hset_eq : (((lo + 1) :: (((List.range j).filter predR).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad).set
                  (1 + (((List.range j).filter predR).take (q - 1)).length)
                  ((pairEnds slices)[j + j]'(by wr_omega)) =
                  ((lo + 1) :: (((List.range (j + 1)).filter predR).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad.tail := by
                have hlm : ((lo + 1) :: (((List.range j).filter predR).take (q - 1)).map
                      fun t => (slices.getD t (0, 0)).1).length =
                    1 + (((List.range j).filter predR).take (q - 1)).length := by
                  rw [List.length_cons, List.length_map]; wr_omega
                rw [← hlm, list_set_append_pad hpad_pos, htake_step, List.map_append, List.map_singleton,
                  hget_sl, List.getD_eq_getElem slices (0, 0) (by wr_omega), List.cons_append]
              sep_apply (congrArg (Assn.list chosenPtr) hset_eq)
              sep_step -- cnt := cnt + 1
              all_goals first
                | (simp only [htake_step, List.length_append, List.length_singleton, List.length_tail]; try wr_omega)
                | (unfold crossesPosWCost; push_cast; wr_omega)
            · have hpf : predR j = false := by
                rw [hpj_eq]; cases h : crossesPos x b (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2
                · rfl
                · rw [h] at hcr; simp [hcr] at hcond_3
              sep_apply (show Assn.list chosenPtr
                    (((lo + 1) :: (((List.range j).filter predR).take (q - 1)).map
                      fun t => (slices.getD t (0, 0)).1) ++ pad) =
                  Assn.list chosenPtr
                    (((lo + 1) :: (((List.range (j + 1)).filter predR).take (q - 1)).map
                      fun t => (slices.getD t (0, 0)).1) ++ pad) by
                simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil])
              sep_step -- skip
              all_goals first
                | (simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil]; try wr_omega)
                | (unfold crossesPosWCost; push_cast; wr_omega)
        · have hge : q - 1 ≤ ((List.range j).filter predR).length := by
            simp only [List.length_take] at hcond_1; wr_omega
          have htake_same : (((List.range (j + 1)).filter predR).take (q - 1)) =
              (((List.range j).filter predR).take (q - 1)) := by
            rw [hfilt_step, List.take_append_of_le_length hge]
          sep_apply (show Assn.list chosenPtr
                (((lo + 1) :: (((List.range j).filter predR).take (q - 1)).map
                  fun t => (slices.getD t (0, 0)).1) ++ pad) =
              Assn.list chosenPtr
                (((lo + 1) :: (((List.range (j + 1)).filter predR).take (q - 1)).map
                  fun t => (slices.getD t (0, 0)).1) ++ pad) by
            rw [htake_same])
          sep_step -- skip
          all_goals (rw [htake_same]; try wr_omega)
      · have hpad_nil : pad = [] := by
          have h1 : 1 + (rightList.take (q - 1)).length + pad.length = q := by assumption
          have hRge' : q - 1 ≤ rightList.length := hRge
          have hlt_r := List.length_take (i := q - 1) (l := rightList)
          exact List.eq_nil_of_length_eq_zero (by wr_omega)
        subst hpad_nil
        sep_apply (show Assn.list chosenPtr (((lo + 1) :: (rightList.take (q - 1)).map
              fun t => (slices.getD t (0, 0)).1) ++ []) =
            Assn.list chosenPtr ((lo + 1) :: (rightList.take (q - 1)).map fun t => (slices.getD t (0, 0)).1) by
          simp)
        sep_step -- return 0
      all_goals (simp [hchlen]; wr_omega)
    · -- Left half wins (`q - 1 ≤ leftList.length`)
      have hLge : q - 1 ≤ leftList.length := by wr_omega
      have hLvalid := hfc.2.1 hLge
      sep_step -- mem[chosenPtr] := lo
      sep_run -- seq_assoc + cnt := 1
      have hinit_l : Assn.list chosenPtr (inp.initChosen.set 0 lo) =
          Assn.list chosenPtr ((lo :: (((List.range 0).filter predL).take (q - 1)).map
            fun t => (slices.getD t (0, 0)).1) ++ inp.initChosen.tail) := by
        cases hc : inp.initChosen with
        | nil => simp [hc] at hch_pos
        | cons hd tl => simp
      sep_apply hinit_l
      sep_for (fun j (st : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let pre := lo :: (((List.range j).filter predL).take (q - 1)).map fun t => (slices.getD t (0, 0)).1
        let cntJ := 1 + (((List.range j).filter predL).take (q - 1)).length
        ⟨[q, u, segsPtr, slicesPtr, pairsPtr, idx, chosenPtr, lo, a, b, x,
          leftList.length, j, st.2.1, st.2.2.1, st.2.2.2.1, cntJ, st.2.2.2.2],
          j ≤ u ∧ cntJ + st.1.length = q,
          290 * (u - j) + 30,
          [Assn.list segsPtr (flatSegRecs Ps segs),
           Assn.list slicesPtr (pairEnds slices),
           Assn.list pairsPtr (pairEnds idxPairs),
           Assn.list chosenPtr (pre ++ st.1)]⟩)
        with ⟨pad, c2_old, d2_old, cr2_old, g2_old⟩
      · have hfilt_step := list_filter_range_step predL j
        sep_step -- if cnt < q
        · have hlt_q1 : ((List.range j).filter predL).length < q - 1 := by
            simp only [List.length_take] at hcond_1; wr_omega
          sep_step -- if j == idx
          · have hpf : predL j = false := by simp [predL, hcond_2]
            sep_apply (show Assn.list chosenPtr
                  ((lo :: (((List.range j).filter predL).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad) =
                Assn.list chosenPtr
                  ((lo :: (((List.range (j + 1)).filter predL).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad) by
              simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil])
            sep_step -- skip
            all_goals (simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil]; try wr_omega)
          · have hget_j := pairEnds_getElem_pair (ps := idxPairs) (k := j) (by wr_omega)
            have hc_fit : (idxPairs[j]'(by wr_omega)).1 < 2 ^ w :=
              hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
            have hd_fit : (idxPairs[j]'(by wr_omega)).2 < 2 ^ w :=
              hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
            have hpj_eq : predL j = crossesPos a x (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2 := by
              dsimp only [predL]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]; simp [hcond_2]
            sep_step -- c
            sep_step -- d
            sep_step from (a, x, (idxPairs[j]'(by wr_omega)).1, (idxPairs[j]'(by wr_omega)).2)
            sep_step -- if cr == 1
            · have hpt : predL j = true := by
                rw [hpj_eq]; cases h : crossesPos a x (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2
                · rw [h] at hcr; simp [hcr] at hcond_3
                · rfl
              have htake_step : (((List.range (j + 1)).filter predL).take (q - 1)) =
                  (((List.range j).filter predL).take (q - 1)) ++ [j] := by
                simp only [hfilt_step, hpt, ↓reduceIte]
                rw [List.take_append,
                  List.take_of_length_le (by wr_omega : ((List.range j).filter predL).length ≤ q - 1)]
                congr 1; simp [show 1 ≤ q - 1 - ((List.range j).filter predL).length by wr_omega]
              have hpad_pos : 0 < pad.length := by wr_omega
              have hget_sl := (pairEnds_getElem_pair (ps := slices) (k := j) (by wr_omega)).1
              sep_step -- g
              sep_step -- mem[chosenPtr + cnt] := g
              have hset_eq : ((lo :: (((List.range j).filter predL).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad).set
                  (1 + (((List.range j).filter predL).take (q - 1)).length)
                  ((pairEnds slices)[j + j]'(by wr_omega)) =
                  (lo :: (((List.range (j + 1)).filter predL).take (q - 1)).map
                    fun t => (slices.getD t (0, 0)).1) ++ pad.tail := by
                have hlm : (lo :: (((List.range j).filter predL).take (q - 1)).map
                      fun t => (slices.getD t (0, 0)).1).length =
                    1 + (((List.range j).filter predL).take (q - 1)).length := by
                  rw [List.length_cons, List.length_map]; wr_omega
                rw [← hlm, list_set_append_pad hpad_pos, htake_step, List.map_append, List.map_singleton,
                  hget_sl, List.getD_eq_getElem slices (0, 0) (by wr_omega), List.cons_append]
              sep_apply (congrArg (Assn.list chosenPtr) hset_eq)
              sep_step -- cnt := cnt + 1
              all_goals first
                | (simp only [htake_step, List.length_append, List.length_singleton, List.length_tail]; try wr_omega)
                | (unfold crossesPosWCost; push_cast; wr_omega)
            · have hpf : predL j = false := by
                rw [hpj_eq]; cases h : crossesPos a x (idxPairs[j]'(by wr_omega)).1 (idxPairs[j]'(by wr_omega)).2
                · rfl
                · rw [h] at hcr; simp [hcr] at hcond_3
              sep_apply (show Assn.list chosenPtr
                    ((lo :: (((List.range j).filter predL).take (q - 1)).map
                      fun t => (slices.getD t (0, 0)).1) ++ pad) =
                  Assn.list chosenPtr
                    ((lo :: (((List.range (j + 1)).filter predL).take (q - 1)).map
                      fun t => (slices.getD t (0, 0)).1) ++ pad) by
                simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil])
              sep_step -- skip
              all_goals first
                | (simp only [hfilt_step, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil]; try wr_omega)
                | (unfold crossesPosWCost; push_cast; wr_omega)
        · have hge : q - 1 ≤ ((List.range j).filter predL).length := by
            simp only [List.length_take] at hcond_1; wr_omega
          have htake_same : (((List.range (j + 1)).filter predL).take (q - 1)) =
              (((List.range j).filter predL).take (q - 1)) := by
            rw [hfilt_step, List.take_append_of_le_length hge]
          sep_apply (show Assn.list chosenPtr
                ((lo :: (((List.range j).filter predL).take (q - 1)).map
                  fun t => (slices.getD t (0, 0)).1) ++ pad) =
              Assn.list chosenPtr
                ((lo :: (((List.range (j + 1)).filter predL).take (q - 1)).map
                  fun t => (slices.getD t (0, 0)).1) ++ pad) by
            rw [htake_same])
          sep_step -- skip
          all_goals (rw [htake_same]; try wr_omega)
      · have hpad_nil : pad = [] := by
          have h1 : 1 + (leftList.take (q - 1)).length + pad.length = q := by assumption
          have hlt_l := List.length_take (i := q - 1) (l := leftList)
          exact List.eq_nil_of_length_eq_zero (by wr_omega)
        subst hpad_nil
        sep_apply (show Assn.list chosenPtr ((lo :: (leftList.take (q - 1)).map
              fun t => (slices.getD t (0, 0)).1) ++ []) =
            Assn.list chosenPtr (lo :: (leftList.take (q - 1)).map fun t => (slices.getD t (0, 0)).1) by
          simp)
        sep_step -- return 0
      all_goals (simp [hchlen]; wr_omega)
  · unfold finalizeCrossCost; simp only [Nat.sub_zero]; push_cast; wr_omega

end MinorDecomp
