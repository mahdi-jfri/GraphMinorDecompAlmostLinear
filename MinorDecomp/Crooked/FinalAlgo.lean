module

public import MinorDecomp.Crooked.FinalMath
public import MinorDecomp.Crooked.FinalThinAlgo
public import MinorDecomp.Crooked.FinalCrossAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Top-Level Finalizer `finalizeTx` for Lemma 12.1
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Complete finalization procedure: dispatches on `totalVisits slices ≤ 1` (`finalizeThin` vs
single-restriction + `finalizeThin` vs `finalizeCross`) and emits the final proper crooked
transaction `T.encode` at `outPtr`, returning `outPtr + T.encode.length`. -/
wram_def finalizeTx (singleP thinP crossP emitP : ℕ)
    (q, u, txPtr, segsPtr, slicesPtr, pairsPtr, ePtr, chosenPtr, outPtr) {
  idx2 := u
  for k in 0 .. u {
    if idx2 == u {
      lo := mem[slicesPtr + (k + k)]
      hi := mem[slicesPtr + (k + k + 1)]
      len := hi - lo
      if 1 < len {
        idx2 := k
      } else {
        skip
      }
    } else {
      skip
    }
  }
  if idx2 == u {
    t := thinP(q, u, slicesPtr, pairsPtr, ePtr, chosenPtr)
  } else {
    lo := mem[slicesPtr + (idx2 + idx2)]
    x := mem[segsPtr + 6 * (lo + 1)]
    ok1 := singleP(u, pairsPtr, ePtr, idx2, x, 1)
    if ok1 == 1 {
      mem[slicesPtr + (idx2 + idx2 + 1)] := lo + 1
      t := thinP(q, u, slicesPtr, pairsPtr, ePtr, chosenPtr)
    } else {
      ok2 := singleP(u, pairsPtr, ePtr, idx2, x, 0)
      if ok2 == 1 {
        mem[slicesPtr + (idx2 + idx2)] := lo + 1
        t := thinP(q, u, slicesPtr, pairsPtr, ePtr, chosenPtr)
      } else {
        t := crossP(q, u, segsPtr, slicesPtr, pairsPtr, idx2, chosenPtr)
      }
    }
  }
  outEnd := emitP(txPtr, q, chosenPtr, segsPtr, outPtr)
  return outEnd
}

structure FinalizeTxInput where
  S : Society
  q : ℕ
  Ps : List Path
  F : TrimmedSegFamily S (2 * q - 2) Ps
  segs : List PathSeg
  chainBase : Fin (2 * q - 2) → ℕ
  slices : List (ℕ × ℕ)
  initE : List ℕ
  initChosen : List ℕ
  outBud : ℕ
  ro : ℕ

def finalizeTxSpec (w : ℕ) : Spec FinalizeTxInput where
  pre := fun inp args =>
    ⨆ (txPtr : ℕ) (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (chosenPtr : ℕ) (outPtr : ℕ),
      let u := 2 * inp.q - 2
      let txWords := (Transaction.mk inp.Ps).encode
      ⌜args = [inp.q, u, txPtr, segsPtr, slicesPtr, pairsPtr, ePtr, chosenPtr, outPtr] ∧
        inp.S.IsValid ∧ 4 ≤ inp.q ∧
        inp.Ps.length = u ∧
        (∀ k (hk : k < inp.Ps.length), (inp.Ps[k]'hk).verts.length = (inp.Ps[k]'hk).edges.length + 1) ∧
        inp.initE.length = 2 * u ∧ inp.initChosen.length = inp.q ∧
        2 * txWords.length + 3 * inp.q + 1 ≤ inp.outBud ∧
        (∀ p : Fin u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        VisitInv inp.S u inp.Ps inp.F inp.segs inp.chainBase inp.slices ∧
        totalVisits inp.slices ≤ 1 ∧
        inp.segs.length < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        txPtr + txWords.length < 2 ^ w ∧
        segsPtr + 6 * inp.segs.length < 2 ^ w ∧
        slicesPtr + 2 * u < 2 ^ w ∧
        pairsPtr + 2 * u < 2 ^ w ∧
        ePtr + 2 * u < 2 ^ w ∧
        chosenPtr + inp.q < 2 ^ w ∧
        outPtr + inp.outBud + inp.ro < 2 ^ w⌝ *
      Assn.list txPtr txWords *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr inp.initE *
      Assn.list chosenPtr inp.initChosen *
      Assn.tank outPtr (inp.outBud + inp.ro)
  post := fun inp args ret =>
    ⨆ (txPtr : ℕ) (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (chosenPtr : ℕ) (outPtr : ℕ)
      (slices' : List (ℕ × ℕ)) (outE : List ℕ) (chosen : List ℕ) (T : Transaction),
      let u := 2 * inp.q - 2
      let txWords := (Transaction.mk inp.Ps).encode
      ⌜args = [inp.q, u, txPtr, segsPtr, slicesPtr, pairsPtr, ePtr, chosenPtr, outPtr] ∧
        ret = outPtr + T.encode.length ∧
        slices'.length = u ∧ outE.length = 2 * u ∧ chosen.length = inp.q ∧
        T.encode.length ≤ inp.outBud ∧
        T.IsTransaction inp.S ∧ T.IsCrooked inp.S.sites ∧ T.paths.length = inp.q⌝ *
      Assn.list txPtr txWords *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds slices') *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs slices')) *
      Assn.list ePtr outE *
      Assn.list chosenPtr chosen *
      Assn.list outPtr T.encode *
      Assn.tank (outPtr + T.encode.length) (inp.outBud - T.encode.length + inp.ro)

def finalizeTxCost (q txLen : ℕ) : ℕ :=
  let u := 2 * q - 2
  2 * trySingleCropCost u + finalizeThinCost u + finalizeCrossCost u +
    emitFinalTxCost q (2 * txLen + 3 * q + 1) + 90 * u + 200

set_option maxHeartbeats 1600000 in
theorem finalizeTx_meets {w : ℕ} {p : Program} {f singleP thinP crossP emitP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (finalizeTx singleP thinP crossP emitP))
    (hsingle : Meets w p singleP ((trySingleCropSpec w).withCost fun x _ => trySingleCropCost x.1.length))
    (hthin : Meets w p thinP ((finalizeThinSpec w).withCost fun inp _ => finalizeThinCost (2 * inp.q - 2)))
    (hcross : Meets w p crossP ((finalizeCrossSpec w).withCost fun inp _ => finalizeCrossCost (2 * inp.q - 2)))
    (hemit : Meets w p emitP ((emitFinalTxSpec w).withCost fun x _ =>
      emitFinalTxCost x.2.2.1.length (chosenTx x.1 x.2.1 x.2.2.1).encode.length)) :
    Meets w p f ((finalizeTxSpec w).withCost fun inp _ =>
      finalizeTxCost inp.q (Transaction.mk inp.Ps).encode.length) := by
  sep_enter inp with hS hq hPs_len hPs_pe hElen hchlen hbud hbase_le hbase_get hinv h1v
    hsegsfit hnfit htxptr hsegptr hslptr hprptr heptr hchptr houtptr
  wr_set S := inp.S; wr_set q := inp.q; let u := 2 * q - 2; wr_set Ps := inp.Ps; wr_set F := inp.F
  wr_set segs := inp.segs; wr_set chainBase := inp.chainBase; wr_set slices := inp.slices
  let txWords := (Transaction.mk Ps).encode
  wr_set idxPairs := sliceIdxPairs segs slices
  have hlen : slices.length = u := hinv.1
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen, u]
  have hidx_ge2 : 2 ≤ idxPairs.length := by rw [hidx_len]; dsimp only [u]; wr_omega
  have hpr_fit : ∀ v ∈ pairEnds idxPairs, v < 2 ^ w :=
    fun v hv => lt_trans (hinv.2.2.2.2.1 v hv) hnfit
  have hflat_len : (flatSegRecs Ps segs).length = 6 * segs.length := flatSegRecs_length Ps segs
  have hpe_sl_len : (pairEnds slices).length = 2 * u := by rw [length_pairEnds, hlen]
  have hpe_pr_len : (pairEnds idxPairs).length = 2 * u := by rw [length_pairEnds, hidx_len]
  sep_step -- idx2 := u
  -- Scan for a length-2 slice:
  sep_for (fun k (st : ℕ × ℕ × ℕ) =>
    ⟨[q, u, txPtr, segsPtr, slicesPtr, pairsPtr, ePtr, chosenPtr, outPtr,
      firstLen2UpTo slices k, k, st.1, st.2.1, st.2.2, 0, 0, 0, 0, 0],
      k ≤ u,
      70 * (u - k) + (2 * trySingleCropCost u + finalizeThinCost u + finalizeCrossCost u +
        emitFinalTxCost q (2 * txWords.length + 3 * q + 1) + 160),
      [Assn.list txPtr txWords,
       Assn.list segsPtr (flatSegRecs Ps segs),
       Assn.list slicesPtr (pairEnds slices),
       Assn.list pairsPtr (pairEnds idxPairs),
       Assn.list ePtr inp.initE,
       Assn.list chosenPtr inp.initChosen,
       Assn.tank outPtr (inp.outBud + inp.ro)]⟩)
    with ⟨lo_old, hi_old, len_old⟩
  · have hf_le := firstLen2UpTo_le slices k (by wr_omega)
    have hget := pairEnds_getElem_pair (ps := slices) (k := k) (by wr_omega)
    have hne_k : (slices[k]'(by wr_omega)).1 < (slices[k]'(by wr_omega)).2 :=
      (hinv.2.1 k hhi).choose_spec.2.1
    sep_step -- if idx2 == u
    · sep_step -- lo
      sep_step -- hi
      sep_step -- len := hi - lo
      have hlo_eq : lo = (slices[k]'(by wr_omega)).1 := hlo_1.trans hget.1
      have hhi_eq : hi = (slices[k]'(by wr_omega)).2 := hhi_1.trans hget.2
      sep_step -- if 1 < len
      · sep_step -- idx2 := k
        have hhit : 1 < (slices[k]'(by wr_omega)).2 - (slices[k]'(by wr_omega)).1 := by
          rw [← hlo_eq, ← hhi_eq]; exact hcond_1
        simp only [firstLen2UpTo, hcond, ↓reduceIte, hlen, u]
        rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)]; simp [hhit]
      · sep_step -- skip
        have hnot : ¬ 1 < (slices[k]'(by wr_omega)).2 - (slices[k]'(by wr_omega)).1 := by
          rw [← hlo_eq, ← hhi_eq]; wr_omega
        simp only [firstLen2UpTo, hcond, ↓reduceIte, hlen, u]
        rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)]; simp [hnot]
    · sep_step -- skip
      simp [firstLen2UpTo, hcond, hlen, u]
  · -- After scan: `idx2 = firstLen2UpTo slices u`
    have hspec := firstLen2UpTo_spec slices u (by wr_omega)
    have hemit_mono : ∀ (ch : List ℕ), ChosenTxValid S u q Ps F segs ch →
        emitFinalTxCost ch.length (chosenTx Ps segs ch).encode.length ≤
          emitFinalTxCost q (2 * txWords.length + 3 * q + 1) := by
      intro ch hcv; unfold emitFinalTxCost
      have h1 : ch.length = q := hcv.1
      have h2 : (chosenTx Ps segs ch).encode.length ≤ 2 * txWords.length + 3 * q + 1 := hcv.2.2.2.2.2
      wr_omega
    sep_step -- if idx2 == u
    · -- `totalVisits slices = 0`: call `thinP`, then `emitP`!
      have htv0 : totalVisits slices = 0 := by
        rcases hspec with ⟨hlt, _⟩ | ⟨_, hall⟩
        · have := hlen; dsimp only [u] at hcond hlt this; wr_omega
        · unfold totalVisits; apply List.sum_eq_zero; intro v hv
          obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hv
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsl
          have := hall j (by rw [← hlen]; exact hj); wr_omega
      sep_step from (⟨S, q, Ps, F, segs, chainBase, slices, inp.initE, inp.initChosen⟩ : FinalizeThinInput)
      have hcv : ChosenTxValid S u q Ps F segs chosen := ‹ChosenTxValid S u q Ps F segs chosen›
      sep_step from (Ps, segs, chosen, inp.outBud, inp.ro)
      sep_step -- return outEnd
      all_goals first
        | exact hcv.2.1 | exact hcv.2.2.1 | exact hcv.2.2.2.1 | exact hcv.2.2.2.2.1
        | (have := hcv.1; have := hcv.2.2.2.2.2; dsimp only [u, txWords] at *; wr_omega)
        | (have := hcv.1; have := hemit_mono chosen hcv; dsimp only [u, txWords] at *; wr_omega)
    · -- `idx2 < u` is the unique length-2 slice!
      have hidx_lt : firstLen2UpTo slices u < u := by
        have := firstLen2UpTo_le slices u (by wr_omega); dsimp only [u] at hcond this ⊢; wr_omega
      have hgt1 : 1 < (slices[firstLen2UpTo slices u]'(by wr_omega)).2 -
          (slices[firstLen2UpTo slices u]'(by wr_omega)).1 := by
        rcases hspec with ⟨_, h1⟩ | ⟨heq, _⟩
        · rwa [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at h1
        · have := hlen; dsimp only [u] at hcond heq this; wr_omega
      wr_set idx := firstLen2UpTo slices u
      have hfl2 := finalize_len2_single_crops hS hq F hbase_get hinv h1v hidx_lt hgt1
      wr_set lo0 := (slices[idx]'(by wr_omega)).1
      wr_set x0 := (segs.getD (lo0 + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos
      have hlo1_lt : lo0 + 1 < segs.length := by
        obtain ⟨pi, _, _, hphi, _⟩ := hinv.2.1 idx hidx_lt; have := hbase_le pi; wr_omega
      have hx_fit : x0 < 2 ^ w := lt_trans hfl2.2.2.1 hnfit
      have hget_lo : (pairEnds slices)[idx + idx]'(by wr_omega) = lo0 := (pairEnds_getElem_pair (by wr_omega)).1
      have hget_x : (flatSegRecs Ps segs)[6 * (lo0 + 1)]'(by wr_omega) = x0 := by
        have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := lo0 + 1) (r := 0) hlo1_lt (by wr_omega)
        simp only [Nat.add_zero, segRecWords, List.getElem_cons_zero] at h
        rw [h, ← List.getD_eq_getElem _ _ hlo1_lt]
      sep_step -- seq_assoc
      sep_step with hloVal -- lo := mem[slicesPtr + (idx2 + idx2)]
      have hlo_eq : lo = lo0 := hloVal.trans hget_lo
      subst hlo_eq
      sep_step -- seq_assoc
      sep_step with hxVal -- x := mem[segsPtr + 6 * (lo + 1)]
      have hx_eq : x = x0 := hxVal.trans hget_x
      subst hx_eq
      -- Try 1: `cropFirst` at `(idx, x)`
      sep_step -- seq_assoc
      sep_step from (idxPairs, inp.initE, idx, x0, true)
      wr_set cfPairs := singleCropPairs idxPairs idx x0 true
      have hcf_eq : cfPairs = cropFirst idxPairs ⟨idx, by wr_omega⟩ x0 :=
        singleCropPairs_true_eq (by wr_omega) x0
      have hcf_len : cfPairs.length = u := by rw [singleCropPairs_length, hidx_len]
      have hE1_len : (insertionSort (pairEnds cfPairs)).length = 2 * u := by
        rw [(insertionSort_perm _).length_eq, length_pairEnds, hcf_len]
      sep_step -- if ok1 == 1
      · have hhit1 : findCrookedSplitIdx (cropFirst idxPairs ⟨idx, by wr_omega⟩ x0) < u := by
          rw [hok1] at hcond_1; rw [← hcf_eq]; by_contra h; simp [cfPairs, hidx_len, h] at hcond_1
        have ⟨hsp1, hinv1, htv1⟩ := hfl2.2.2.2.1 hhit1
        have hpr1_eq : (if decide (findCrookedSplitIdx cfPairs < idxPairs.length) then cfPairs else idxPairs) =
            sliceIdxPairs segs (slices.set idx (lo0, lo0 + 1)) := by
          simp only [hidx_len, hcf_eq, hhit1, decide_true, ↓reduceIte]; exact hsp1.symm
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr1_eq)
        sep_step -- seq_assoc
        sep_step -- mem[slicesPtr + (idx2 + idx2 + 1)] := lo + 1
        sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_snd_pair slices (by wr_omega) (lo0 + 1)))
        sep_step from (⟨S, q, Ps, F, segs, chainBase, slices.set idx (lo0, lo0 + 1),
          insertionSort (pairEnds cfPairs), inp.initChosen⟩ : FinalizeThinInput)
        have hcv : ChosenTxValid S u q Ps F segs chosen := ‹ChosenTxValid S u q Ps F segs chosen›
        sep_step from (Ps, segs, chosen, inp.outBud, inp.ro)
        sep_step -- return outEnd
        all_goals first
          | (simp; done) | exact hcv.2.1 | exact hcv.2.2.1 | exact hcv.2.2.2.1 | exact hcv.2.2.2.2.1
          | (have := hcv.1; have := hcv.2.2.2.2.2; dsimp only [u, txWords] at *; wr_omega)
          | (have := hcv.1; have := hemit_mono chosen hcv; rw [hidx_len]; dsimp only [u, txWords] at *; wr_omega)
      · have hmiss1 : ¬ findCrookedSplitIdx (cropFirst idxPairs ⟨idx, by wr_omega⟩ x0) < u := by
          rw [hok1] at hcond_1; intro h; rw [← hcf_eq] at h; simp [cfPairs, hidx_len, h] at hcond_1
        have hpr_b1 : (if decide (findCrookedSplitIdx cfPairs < idxPairs.length) then cfPairs else idxPairs) =
            idxPairs := by simp only [hidx_len, hcf_eq, hmiss1, decide_false, Bool.false_eq_true, ↓reduceIte]
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_b1)
        -- Try 2: `cropSecond` at `(idx, x)`
        sep_step -- seq_assoc
        sep_step from (idxPairs, insertionSort (pairEnds cfPairs), idx, x0, false)
        wr_set csPairs := singleCropPairs idxPairs idx x0 false
        have hcs_eq : csPairs = cropSecond idxPairs ⟨idx, by wr_omega⟩ x0 :=
          singleCropPairs_false_eq (by wr_omega) x0
        have hcs_len : csPairs.length = u := by rw [singleCropPairs_length, hidx_len]
        have hE2_len : (insertionSort (pairEnds csPairs)).length = 2 * u := by
          rw [(insertionSort_perm _).length_eq, length_pairEnds, hcs_len]
        sep_step -- if ok2 == 1
        · have hhit2 : findCrookedSplitIdx (cropSecond idxPairs ⟨idx, by wr_omega⟩ x0) < u := by
            rw [hok2] at hcond_2; rw [← hcs_eq]; by_contra h; simp [csPairs, hidx_len, h] at hcond_2
          have ⟨hsp2, hinv2, htv2⟩ := hfl2.2.2.2.2 hhit2
          have hpr2_eq : (if decide (findCrookedSplitIdx csPairs < idxPairs.length) then csPairs else idxPairs) =
              sliceIdxPairs segs (slices.set idx (lo0 + 1, lo0 + 2)) := by
            simp only [hidx_len, hcs_eq, hhit2, decide_true, ↓reduceIte]; exact hsp2.symm
          sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr2_eq)
          sep_step -- seq_assoc
          sep_step -- mem[slicesPtr + (idx2 + idx2)] := lo + 1
          have hsl2_eq : (pairEnds slices).set (idx + idx) (lo0 + 1) =
              pairEnds (slices.set idx (lo0 + 1, lo0 + 2)) := by
            have h := pairEnds_set_fst_pair slices (k := idx) (by wr_omega) (lo0 + 1)
            simpa [hfl2.1] using h
          sep_apply (congrArg (Assn.list slicesPtr) hsl2_eq)
          sep_step from (⟨S, q, Ps, F, segs, chainBase, slices.set idx (lo0 + 1, lo0 + 2),
            insertionSort (pairEnds csPairs), inp.initChosen⟩ : FinalizeThinInput)
          have hcv : ChosenTxValid S u q Ps F segs chosen := ‹ChosenTxValid S u q Ps F segs chosen›
          sep_step from (Ps, segs, chosen, inp.outBud, inp.ro)
          sep_step -- return outEnd
          all_goals first
            | (simp; done) | exact hcv.2.1 | exact hcv.2.2.1 | exact hcv.2.2.2.1 | exact hcv.2.2.2.2.1
            | (have := hcv.1; have := hcv.2.2.2.2.2; dsimp only [u, txWords] at *; wr_omega)
            | (have := hcv.1; have := hemit_mono chosen hcv; rw [hidx_len]; dsimp only [u, txWords] at *; wr_omega)
        · -- Both single restrictions missed -> call `crossP`, then `emitP`!
          have hmiss2 : ¬ findCrookedSplitIdx (cropSecond idxPairs ⟨idx, by wr_omega⟩ x0) < u := by
            rw [hok2] at hcond_2; intro h; rw [← hcs_eq] at h; simp [csPairs, hidx_len, h] at hcond_2
          have hpr_b2 : (if decide (findCrookedSplitIdx csPairs < idxPairs.length) then csPairs else idxPairs) =
              idxPairs := by simp only [hidx_len, hcs_eq, hmiss2, decide_false, Bool.false_eq_true, ↓reduceIte]
          sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_b2)
          sep_step from (⟨S, q, Ps, F, segs, chainBase, slices, idx, inp.initChosen⟩ : FinalizeCrossInput)
          have hcv : ChosenTxValid S u q Ps F segs chosen := ‹ChosenTxValid S u q Ps F segs chosen›
          sep_step from (Ps, segs, chosen, inp.outBud, inp.ro)
          sep_step -- return outEnd
          all_goals first
            | exact hcv.2.1 | exact hcv.2.2.1 | exact hcv.2.2.2.1 | exact hcv.2.2.2.2.1
            | (have := hcv.1; have := hcv.2.2.2.2.2; dsimp only [u, txWords] at *; wr_omega)
            | (have := hcv.1; have := hemit_mono chosen hcv; rw [hidx_len]; dsimp only [u, txWords] at *; wr_omega)
            | (intro k hk hne; rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)]; exact hfl2.2.1 k hk hne)
            | (rw [List.getD_eq_getElem slices (0, 0) (by wr_omega), singleCropPairs_true_eq (by rw [show (sliceIdxPairs segs slices).length = u from hidx_len]; wr_omega)]; exact hmiss1)
            | (rw [List.getD_eq_getElem slices (0, 0) (by wr_omega), singleCropPairs_false_eq (by rw [show (sliceIdxPairs segs slices).length = u from hidx_len]; wr_omega)]; exact hmiss2)
  -- Entry of length-2 scan loop
  all_goals (first
    | (rw [hidx2]; simp [firstLen2UpTo, hlen, u])
    | (simp only [finalizeTxCost, u, txWords, Nat.sub_zero]; push_cast; wr_omega))

end MinorDecomp
