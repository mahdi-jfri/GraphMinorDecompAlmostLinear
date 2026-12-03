module

public import MinorDecomp.Dyn.WramDynOpsUnifBk3
public import MinorDecomp.Dyn.WramZetaDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform-Constant Verification of Zeta DP Helper, Evaluation, and Step Modules (`WramDynOpsUnifZeta`)

Lifts `zetaDPMod`, `zetaHelpersMod`, `zetaEvalMod`, and `zetaStepMod` to uniform-constant `Meets`
statements (constants quantified before word size, program, and placement), using the underlying
`*_meets` theorems directly.
-/

public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `zetaDPMod` -/

private theorem zetaInsert_unif (K1 K2 K3 K4 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f checkP sliceEqP isoP lexLtP copyP : ℕ},
      prog.procs[f]? = some (zetaInsert checkP copyP) →
      prog.procs[checkP]? = some (zetaCheckOne sliceEqP isoP lexLtP) →
      Meets ws prog sliceEqP ((sliceEqualSpec ws).withCost fun x _ => K1 * (x.2.2.2.2 + 1)) →
      Meets ws prog isoP ((bkCharModeSpec ws 0).withCost fun (buf1, _, tw, W) _ =>
        let m := buf1.getD 0 0
        K2 * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) →
      Meets ws prog lexLtP ((zetaLexLtSpec ws).withCost fun _ _ => K3 * 1) →
      Meets ws prog copyP ((copySpec ws).withCost fun x _ => K4 * (x.1.length + 1)) →
      Meets ws prog f ((zetaInsertSpec ws).withCost fun d _ =>
        K * ((d.es.length + 1) *
          (zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W))) := by
  refine ⟨K1 + K2 + K3 + 4 * K4 + 350, fun {ws prog f checkP sliceEqP isoP lexLtP copyP}
      hp hpChk hK1 hK2 hK3 hK4 => ?_⟩
  have hK2' : Meets ws prog isoP ((bkCharModeSpec ws 0).withCost fun (_, _, tw, W) _ =>
      K2 * zetaIsoCost tw W) :=
    hK2.conseq (by
      intro ⟨buf1, buf2, tw, W⟩ args
      simp only [Spec.withCost, bkCharModeSpec]
      rw [Assn.iSup_mul]; refine iSup_le fun pq1 => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pq2 => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pperm => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pbounds => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pseen => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pseq1 => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pseq2 => ?_
      rw [Assn.iSup_mul]; refine iSup_le fun pdp => ?_
      rw [show (⌜args = [pq1, pq2, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
            buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
            buf1.getD 0 0 ≤ bkMaxNodes W ∧ buf2.getD 0 0 ≤ bkMaxNodes W ∧
            (∀ i < buf1.getD 0 0, buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
            (∀ i < buf2.getD 0 0, buf2.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
            bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws⌝ *
          Assn.list pq1 buf1 * Assn.list pq2 buf2 *
          Assn.block pperm (buf1.getD 0 0) * Assn.block pbounds (buf1.getD 0 0) * Assn.block pseen (buf1.getD 0 0) *
          Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
          Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))) * $(↑(K2 * zetaIsoCost tw W) : ℤ) =
        ⌜args = [pq1, pq2, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
            buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
            buf1.getD 0 0 ≤ bkMaxNodes W ∧ buf2.getD 0 0 ≤ bkMaxNodes W ∧
            (∀ i < buf1.getD 0 0, buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
            (∀ i < buf2.getD 0 0, buf2.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
            bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws⌝ *
          ((Assn.list pq1 buf1 * Assn.list pq2 buf2 *
            Assn.block pperm (buf1.getD 0 0) * Assn.block pbounds (buf1.getD 0 0) * Assn.block pseen (buf1.getD 0 0) *
            Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
            Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))) * $(↑(K2 * zetaIsoCost tw W) : ℤ)) from by ac_rfl]
      refine Assn.pure_mul_le.mpr fun h => ?_
      have hm_le : buf1.getD 0 0 ≤ bkMaxNodes W := h.2.2.2.1
      have hcost : let m := buf1.getD 0 0; m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1 ≤ zetaIsoCost tw W := by
        intro m
        have hpow : m ^ m ≤ bkMaxNodes W ^ bkMaxNodes W := by
          have h1 : m ^ m ≤ bkMaxNodes W ^ m := Nat.pow_le_pow_left hm_le m
          have hMpos : 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_omega
          exact le_trans h1 (Nat.pow_le_pow_right hMpos hm_le)
        have hfac : m * (W + (tw + 1) * (tw + 1) + 1) + 1 ≤
            bkMaxNodes W * (W + (tw + 1) * (tw + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) 1
        have hmul := Nat.mul_le_mul hpow hfac
        dsimp only [zetaIsoCost]; wr_omega
      wr_set c1 := K2 * (let m := buf1.getD 0 0; m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)
      wr_set c2 := K2 * zetaIsoCost tw W
      have hcred : $(↑c2 : ℤ) ≤ $(↑c1 : ℤ) * Assn.gc := by
        have hle : c1 ≤ c2 := Nat.mul_le_mul_left K2 hcost
        have hsplit : $(↑c2 : ℤ) = $(↑c1 : ℤ) * $(↑(c2 - c1) : ℤ) := by
          rw [← Assn.credits_add]; congr 1; wr_omega
        rw [hsplit]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Int.natCast_nonneg _))
      wr_set P := Assn.list pq1 buf1 * Assn.list pq2 buf2 *
        Assn.block pperm (buf1.getD 0 0) * Assn.block pbounds (buf1.getD 0 0) * Assn.block pseen (buf1.getD 0 0) *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))
      calc P * $(↑c2 : ℤ)
          ≤ P * ($(↑c1 : ℤ) * Assn.gc) := Assn.mul_le_mul_of_le le_rfl hcred
        _ = (P * $(↑c1 : ℤ)) * Assn.gc := by ac_rfl
        _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le (by
            refine Assn.mul_le_mul_of_le ?_ le_rfl
            refine le_iSup_of_le pq1 (le_iSup_of_le pq2 (le_iSup_of_le pperm (le_iSup_of_le pbounds
              (le_iSup_of_le pseen (le_iSup_of_le pseq1 (le_iSup_of_le pseq2 (le_iSup_of_le pdp ?_)))))))
            exact (Assn.le_pure_mul h le_rfl).trans (le_of_eq (by dsimp only [P]; ac_rfl))) le_rfl)
      (fun _ _ _ => Assn.le_mul_gc _)
  have hchk := zetaCheckOne_meets
    (Tseq := fun n => K1 * (n + 1)) (Tiso := fun tw W => K2 * zetaIsoCost tw W) (Tlex := K3 * 1)
    hpChk hK1 hK2' hK3
  have hm := zetaInsert_meets
    (Tchk := fun d => K1 * ((d.ell + 1) * (d.ell + 1) + 1) + K2 * zetaIsoCost d.tw d.W + K3 * 1 + 80)
    (Tcopy := fun n => K4 * (n + 1))
    hp hchk (fun _ => le_rfl) hK4
  refine hm.withCost_mono fun d _ => ?_
  dsimp only
  wr_set C := zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W
  have hC_pos : 1 ≤ C := by dsimp only [C, zetaIsoCost]; wr_omega
  have hZ_le : zetaEntryWords d.tw d.W d.ell + 1 ≤ 4 * C := by
    unfold zetaEntryWords; dsimp only [C, zetaIsoCost]; wr_omega
  have hstep : K1 * ((d.ell + 1) * (d.ell + 1) + 1) + K2 * zetaIsoCost d.tw d.W + K3 * 1 + 80 + 50 ≤
      (K1 + K2 + K3 + 130) * C := by
    have h1 : K1 * ((d.ell + 1) * (d.ell + 1) + 1) ≤ K1 * C :=
      Nat.mul_le_mul_left K1 (by dsimp only [C, zetaIsoCost]; wr_omega)
    have h2 : K2 * zetaIsoCost d.tw d.W ≤ K2 * C := Nat.mul_le_mul_left K2 (by dsimp only [C]; wr_omega)
    have h3 : K3 * 1 ≤ K3 * C := Nat.mul_le_mul_left K3 hC_pos
    have h4 : 130 ≤ 130 * C := Nat.le_mul_of_pos_right 130 hC_pos
    have hsum : (K1 + K2 + K3 + 130) * C = K1 * C + K2 * C + K3 * C + 130 * C := by ring
    wr_omega
  have h1 : d.es.length * (K1 * ((d.ell + 1) * (d.ell + 1) + 1) + K2 * zetaIsoCost d.tw d.W + K3 * 1 + 80 + 50) ≤
      d.es.length * ((K1 + K2 + K3 + 130) * C) := Nat.mul_le_mul_left _ hstep
  have h2 : K4 * (zetaEntryWords d.tw d.W d.ell + 1) ≤ 4 * K4 * C := by
    calc K4 * (zetaEntryWords d.tw d.W d.ell + 1) ≤ K4 * (4 * C) := Nat.mul_le_mul_left K4 hZ_le
      _ = 4 * K4 * C := by ring
  have h3 : 220 ≤ 220 * C := Nat.le_mul_of_pos_right 220 hC_pos
  have htot : (K1 + K2 + K3 + 4 * K4 + 350) * ((d.es.length + 1) * C) =
      d.es.length * ((K1 + K2 + K3 + 130) * C) +
      d.es.length * ((4 * K4 + 220) * C) +
      (K1 + K2 + K3 + 130) * C + 4 * K4 * C + 220 * C := by ring
  wr_omega

/-- Uniform-constant verification of `zetaDPMod`. -/
theorem zetaDPMod_meets_unif :
    ∃ Klex Kroot Kins : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      zetaDPMod.Placed prog idx →
      Meets ws prog (idx "zetaLexLt") ((zetaLexLtSpec ws).withCost fun _ _ => Klex * 1) ∧
      Meets ws prog (idx "zetaFindRoot") ((zetaFindRootSpec ws).withCost fun ⟨_, _, _, _, _, es⟩ _ =>
        Kroot * (es.length + 1)) ∧
      Meets ws prog (idx "zetaInsert") ((zetaInsertSpec ws).withCost fun d _ =>
        Kins * ((d.es.length + 1) *
          (zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W))) := by
  obtain ⟨Kseq, _, _, _, hbkc⟩ := bkCoreMod_meets_unif
  obtain ⟨_, Kiso, _, _, _, hbkk⟩ := bkChecksMod_meets_unif
  obtain ⟨Kins, hKins⟩ := zetaInsert_unif Kseq Kiso 40 kUnifCopy
  refine ⟨40, 50, Kins, fun {ws prog idx} ha ht hc hk hz => ?_⟩
  have ⟨hseq, _, _, _⟩ := hbkc (ws := ws) ha hc
  have ⟨_, hiso, _, _, _⟩ := hbkk (ws := ws) ha ht hc hk
  have hlex : Meets ws prog (idx "zetaLexLt") ((zetaLexLtSpec ws).withCost fun _ _ => 40 * 1) :=
    (zetaLexLt_meets (hz "zetaLexLt" (fun _ => zetaLexLt) (by simp [zetaDPMod]))).withCost_mono
      fun _ _ => by wr_omega
  have hroot : Meets ws prog (idx "zetaFindRoot")
      ((zetaFindRootSpec ws).withCost fun ⟨_, _, _, _, _, es⟩ _ => 50 * (es.length + 1)) :=
    (zetaFindRoot_meets (hz "zetaFindRoot" (fun _ => zetaFindRoot) (by simp [zetaDPMod]))).withCost_mono
      fun ⟨_, _, _, _, _, es⟩ _ => by dsimp only; wr_omega
  have hpChk := hz "zetaCheckOne"
    (fun i => zetaCheckOne (i "sliceEqual") (i "bkCharIso") (i "zetaLexLt")) (by simp [zetaDPMod])
  have hins := hKins (hz "zetaInsert" (fun i => zetaInsert (i "zetaCheckOne") (i "copy"))
    (by simp [zetaDPMod])) hpChk hseq hiso hlex (copy_meets_unif (ws := ws) ha)
  exact ⟨hlex, hroot, hins⟩

/-! ## Section 2: `zetaHelpersMod` -/

/-- Uniform-constant verification of `zetaHelpersMod`. -/
theorem zetaHelpersMod_meets_unif :
    ∃ Ksub Kadd Kbat Kfnd : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      clCoreMod.Placed prog idx → zetaDPMod.Placed prog idx →
      zetaHelpersMod.Placed prog idx →
      Meets ws prog (idx "zetaSubInd") ((zetaSubIndSpec ws).withCost fun (W, B, S) _ =>
        Ksub * (W + B.card * (S.card + 1) + 1)) ∧
      Meets ws prog (idx "zetaAddAdjMat") ((zetaAddAdjMatSpec ws).withCost fun d _ =>
        Kadd * (d.Vsrc.card * (d.Vsrc.card + 1) * (d.Vdst.card + 1) + 1)) ∧
      Meets ws prog (idx "zetaInsertBatch") ((zetaInsertBatchSpec ws).withCost fun d _ =>
        Kbat * ((d.ell + 1) * (d.ell + 1) +
          d.qs.length * ((d.cap + 1) *
            (zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W + 1)) + 1)) ∧
      Meets ws prog (idx "zetaFindBKState") ((zetaFindBKStateSpec ws).withCost fun ⟨tw, W, qs, _⟩ _ =>
        Kfnd * (qs.length * (zetaIsoCost tw W + 1) + 1)) := by
  obtain ⟨_, Kiso, _, _, _, hbkk⟩ := bkChecksMod_meets_unif
  obtain ⟨_, _, Kins, hdp⟩ := zetaDPMod_meets_unif
  refine ⟨2 * kUnifFill + kClIdxOf + 140, kClIdxOf + 350, kUnifCopy + Kins + 200, Kiso + 200,
    fun {ws prog idx} ha ht hbkc hbkkP hcl hz hzh => ?_⟩
  have hcopy := copy_meets_unif (ws := ws) ha
  have hfill := fill_meets_unif (ws := ws) ha
  have hidx := (clCoreMod_meets_unif (ws := ws) ha ht hcl).1
  have ⟨_, hiso, _, _, _⟩ := hbkk (ws := ws) ha ht hbkc hbkkP
  have ⟨_, _, hins⟩ := hdp (ws := ws) ha ht hbkc hbkkP hz
  have hsub := zetaSubInd_meets
    (hzh "zetaSubInd" (fun i => zetaSubInd (i "fill") (i "clIdxOf")) (by simp [zetaHelpersMod]))
    hfill hidx
  have hrf := zetaReadForb_meets (ws := ws)
    (hzh "zetaReadForb" (fun _ => zetaReadForb) (by simp [zetaHelpersMod]))
  have hcell := zetaAddAdjCell_meets
    (hzh "zetaAddAdjCell" (fun i => zetaAddAdjCell (i "clIdxOf") (i "zetaReadForb"))
      (by simp [zetaHelpersMod])) hidx hrf
  have hrow := zetaAddAdjRow_meets
    (hzh "zetaAddAdjRow" (fun i => zetaAddAdjRow (i "clIdxOf") (i "zetaReadForb") (i "zetaAddAdjCell"))
      (by simp [zetaHelpersMod])) hidx hrf hcell
  have hmat := zetaAddAdjMat_meets
    (hzh "zetaAddAdjMat" (fun i => zetaAddAdjMat (i "zetaAddAdjRow")) (by simp [zetaHelpersMod])) hrow
  have hbat := zetaInsertBatch_meets
    (hzh "zetaInsertBatch" (fun i => zetaInsertBatch (i "copy") (i "zetaInsert"))
      (by simp [zetaHelpersMod])) hcopy hins
  have hfnd := zetaFindBKState_meets
    (hzh "zetaFindBKState" (fun i => zetaFindBKState (i "bkCharIso")) (by simp [zetaHelpersMod])) hiso
  refine ⟨hsub.withCost_mono fun (W, B, S) _ => ?_,
          hmat.withCost_mono fun d _ => ?_,
          hbat.withCost_mono fun d _ => ?_,
          hfnd.withCost_mono fun ⟨tw, W, qs, _⟩ _ => ?_⟩
  · dsimp only
    have h1 : kUnifFill * (W + 2) ≤ (2 * kUnifFill) * (W + 1) := by wr_nlinarith
    have h2 : B.card * (kClIdxOf * (S.card + 1) + 70) =
        kClIdxOf * (B.card * (S.card + 1)) + 70 * B.card := by ring
    have h3 : B.card ≤ B.card * (S.card + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    wr_nlinarith
  · have h1 : (d.Vsrc.card + 1) * (kClIdxOf * (d.Vdst.card + 1) + 170) + 170 ≤
        (kClIdxOf + 350) * ((d.Vsrc.card + 1) * (d.Vdst.card + 1)) := by wr_nlinarith
    have h2 := Nat.mul_le_mul_left d.Vsrc.card h1
    wr_nlinarith
  · wr_set U := (d.cap + 1) * (zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W + 1)
    have h1 : d.qs.length * ((kUnifCopy + Kins + 100) * U) =
        (kUnifCopy + Kins + 100) * (d.qs.length * U) := by ring
    rw [h1]; wr_nlinarith
  · dsimp only
    have h1 : qs.length * (Kiso * zetaIsoCost tw W + 80) ≤
        (Kiso + 200) * (qs.length * (zetaIsoCost tw W + 1)) := by
      have h2 : Kiso * zetaIsoCost tw W + 80 ≤ (Kiso + 200) * (zetaIsoCost tw W + 1) := by wr_nlinarith
      calc qs.length * (Kiso * zetaIsoCost tw W + 80)
          ≤ qs.length * ((Kiso + 200) * (zetaIsoCost tw W + 1)) := Nat.mul_le_mul_left _ h2
        _ = (Kiso + 200) * (qs.length * (zetaIsoCost tw W + 1)) := by ring
    wr_nlinarith

/-! ## Section 3: `zetaEvalMod` -/

private lemma zetaEval_cost_bound_unif (Kfill Ksub Kadd Kbk tw W ell : ℕ) :
    Kfill * ((ell + 1) * (ell + 1) + (W + 1) * (W + 1) + 2 * (W + 1) + 4) +
    Ksub * (3 * W + 3 * (W + 1) * (W + 2) + 3) +
    Kadd * (4 * (W + 1) * (W + 2) * (W + 2) + 4) +
    (W + 1) * ((W + 1) * 120 + 130) +
    Kbk * bkEvalCost tw W (W + 1) 1 1 + 480 ≤
    (4 * Kfill + 6 * Ksub + 5 * Kadd + Kbk + 740) * zetaEvalCost tw W ell := by
  unfold zetaEvalCost
  wr_set E2 := (ell + 1) * (ell + 1)
  wr_set W3 := (W + 1) * (W + 2) * (W + 2)
  wr_set BC := bkEvalCost tw W (W + 1) 1 1
  have hW1_le : (W + 1) * (W + 1) ≤ W3 :=
    le_trans (Nat.mul_le_mul_left _ (by wr_omega)) (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hW1_1 : W + 1 ≤ W3 := le_trans (Nat.le_mul_self (W + 1)) hW1_le
  have hW12 : (W + 1) * (W + 2) ≤ W3 := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hf : E2 + (W + 1) * (W + 1) + 2 * (W + 1) + 4 ≤ 4 * (E2 + W3 + BC + 1) := by wr_omega
  have hs : 3 * W + 3 * (W + 1) * (W + 2) + 3 ≤ 6 * (E2 + W3 + BC + 1) := by
    have : 3 * (W + 1) * (W + 2) = 3 * ((W + 1) * (W + 2)) := by ring
    wr_omega
  have ha : 4 * (W + 1) * (W + 2) * (W + 2) + 4 ≤ 5 * (E2 + W3 + BC + 1) := by
    have : 4 * (W + 1) * (W + 2) * (W + 2) = 4 * W3 := by dsimp only [W3]; ring
    wr_omega
  have hcp : (W + 1) * ((W + 1) * 120 + 130) ≤ 250 * W3 := by
    have : (W + 1) * ((W + 1) * 120 + 130) = 120 * ((W + 1) * (W + 1)) + 130 * (W + 1) := by ring
    wr_omega
  have h1 := Nat.mul_le_mul_left Kfill hf
  have h2 := Nat.mul_le_mul_left Ksub hs
  have h3 := Nat.mul_le_mul_left Kadd ha
  have h4 : Kbk * BC ≤ Kbk * (E2 + W3 + BC + 1) := Nat.mul_le_mul_left Kbk (by wr_omega)
  have h5 : 250 * W3 + 480 ≤ 740 * (E2 + W3 + BC + 1) := by wr_omega
  have hring : (4 * Kfill + 6 * Ksub + 5 * Kadd + Kbk + 740) * (E2 + W3 + BC + 1) =
      Kfill * (4 * (E2 + W3 + BC + 1)) + Ksub * (6 * (E2 + W3 + BC + 1)) +
      Kadd * (5 * (E2 + W3 + BC + 1)) + Kbk * (E2 + W3 + BC + 1) + 740 * (E2 + W3 + BC + 1) := by
    ring
  wr_omega

/-- Uniform-constant verification of `zetaEvalMod`. -/
theorem zetaEvalMod_meets_unif :
    ∃ KeApp KeLeaf KeOne KeTwo : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      bkProjectMod.Placed prog idx → bkSetMod.Placed prog idx →
      bkTransMod.Placed prog idx → clCoreMod.Placed prog idx →
      zetaDPMod.Placed prog idx → zetaHelpersMod.Placed prog idx →
      zetaEvalMod.Placed prog idx →
      Meets ws prog (idx "zetaEvalAppOne") ((zetaEvalAppOneSpec ws).withCost fun d _ =>
        KeApp * zetaEvalCost d.tw d.W d.ell) ∧
      Meets ws prog (idx "zetaEvalLeaf") ((zetaEvalLeafSpec ws).withCost fun d _ =>
        KeLeaf * zetaEvalCost d.tw d.W d.ell) ∧
      Meets ws prog (idx "zetaEvalOneCand") ((zetaEvalOneCandSpec ws).withCost fun d _ =>
        KeOne * zetaEvalCost d.tw d.W d.ell) ∧
      Meets ws prog (idx "zetaEvalTwoCand") ((zetaEvalTwoCandSpec ws).withCost fun d _ =>
        KeTwo * zetaEvalCost d.tw d.W d.ell) := by
  obtain ⟨Ksub, Kadd, _, _, hzhM⟩ := zetaHelpersMod_meets_unif
  obtain ⟨Kbk, hbkM⟩ := bkTransMod_meets_unif
  let C := 4 * kUnifFill + 6 * Ksub + 5 * Kadd + Kbk + 740
  refine ⟨C, C, C, C, fun {ws prog idx} ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze => ?_⟩
  have hfill := fill_meets_unif (ws := ws) ha
  have ⟨hsub, hadd, _, _⟩ := hzhM (ws := ws) ha ht hbkc hbkk hcl hz hzh
  have hbk := hbkM (ws := ws) ha ht hbkc hbkk hbkp hbks hbkt
  have hrf := zetaReadForb_meets (ws := ws)
    (hzh "zetaReadForb" (fun _ => zetaReadForb) (List.Mem.tail _ (List.Mem.head _)))
  have hcrow := zetaCopySubAdjRow_meets
    (hze "zetaCopySubAdjRow" (fun i => zetaCopySubAdjRow (i "zetaReadForb")) (List.Mem.head _)) hrf
  have hcpy := zetaCopySubAdj_meets
    (hze "zetaCopySubAdj" (fun i => zetaCopySubAdj (i "zetaCopySubAdjRow"))
      (List.Mem.tail _ (List.Mem.head _))) hcrow
  have hTbk : ∀ tw W b1 b2 l1 l1' l2 l2', b1 ≤ b2 → l1 ≤ l1' → l2 ≤ l2' →
      Kbk * bkEvalCost tw W b1 l1 l2 ≤ Kbk * bkEvalCost tw W b2 l1' l2' :=
    fun _ _ _ _ _ _ _ _ hb h1 h2 => Nat.mul_le_mul_left Kbk (bkEvalCost_mono hb h1 h2)
  have hp1 := zetaPrepApp_meets
    (hze "zetaPrepApp" (fun i => zetaPrepApp (i "fill") (i "zetaSubInd") (i "zetaAddAdjMat")
      (i "zetaCopySubAdj")) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hfill hsub hadd hcpy
  have h1 := zetaEvalAppOne_meets (Tbk := fun tw W b l1 l2 => Kbk * bkEvalCost tw W b l1 l2)
    (hze "zetaEvalAppOne" (fun i => zetaEvalAppOne (i "zetaPrepApp") (i "bkEval"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hp1 hbk hTbk
  have hp2 := zetaPrepLeaf_meets
    (hze "zetaPrepLeaf" (fun i => zetaPrepLeaf (i "fill") (i "zetaSubInd") (i "zetaCopySubAdj"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    hfill hsub hcpy
  have h2 := zetaEvalLeaf_meets (Tbk := fun tw W b l1 l2 => Kbk * bkEvalCost tw W b l1 l2)
    (hze "zetaEvalLeaf" (fun i => zetaEvalLeaf (i "zetaPrepLeaf") (i "bkEval"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))))) hp2 hbk hTbk
  have hp3 := zetaPrepOne_meets
    (hze "zetaPrepOne" (fun i => zetaPrepOne (i "fill") (i "zetaSubInd") (i "zetaAddAdjMat")
      (i "zetaCopySubAdj"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))))) hfill hsub hadd hcpy
  have h3 := zetaEvalOneCand_meets (Tbk := fun tw W b l1 l2 => Kbk * bkEvalCost tw W b l1 l2)
    (hze "zetaEvalOneCand" (fun i => zetaEvalOneCand (i "zetaPrepOne") (i "bkEval"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) hp3 hbk hTbk
  have hp4s := zetaPrepTwoSubs_meets
    (hze "zetaPrepTwoSubs" (fun i => zetaPrepTwoSubs (i "fill") (i "zetaSubInd"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) hfill hsub
  have hp4w := zetaPrepTwoW_meets
    (hze "zetaPrepTwoW" (fun i => zetaPrepTwoW (i "zetaAddAdjMat"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
    hadd
  have hp4j := zetaPrepTwoJ_meets
    (hze "zetaPrepTwoJ" (fun i => zetaPrepTwoJ (i "zetaAddAdjMat") (i "zetaCopySubAdj"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _)))))))))))) hadd hcpy
  have hp4 := zetaPrepTwo_meets
    (hze "zetaPrepTwo" (fun i => zetaPrepTwo (i "zetaPrepTwoSubs") (i "zetaPrepTwoW") (i "zetaPrepTwoJ"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.head _))))))))))))) hp4s hp4w hp4j
  have h4 := zetaEvalTwoCand_meets (Tbk := fun tw W b l1 l2 => Kbk * bkEvalCost tw W b l1 l2)
    (hze "zetaEvalTwoCand" (fun i => zetaEvalTwoCand (i "zetaPrepTwo") (i "bkEval"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) hp4 hbk hTbk
  refine ⟨h1.withCost_mono fun d _ => ?_, h2.withCost_mono fun d _ => ?_,
          h3.withCost_mono fun d _ => ?_, h4.withCost_mono fun d _ => ?_⟩
  · have hb := zetaEval_cost_bound_unif kUnifFill Ksub Kadd Kbk d.tw d.W d.ell
    have hs : Ksub * (d.W + (d.W + 1) * (d.W + 2) + 1) ≤ Ksub * (3 * d.W + 3 * (d.W + 1) * (d.W + 2) + 3) :=
      Nat.mul_le_mul_left Ksub (by
        have : 3 * (d.W + 1) * (d.W + 2) = 3 * ((d.W + 1) * (d.W + 2)) := by ring
        wr_omega)
    have ha' : Kadd * ((d.W + 1) * (d.W + 2) * (d.W + 2) + 1) ≤
        Kadd * (4 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 4) :=
      Nat.mul_le_mul_left Kadd (by
        have : 4 * (d.W + 1) * (d.W + 2) * (d.W + 2) = 4 * ((d.W + 1) * (d.W + 2) * (d.W + 2)) := by ring
        wr_omega)
    dsimp only [C]; wr_omega
  · have hb := zetaEval_cost_bound_unif kUnifFill Ksub Kadd Kbk d.tw d.W d.ell
    have hs : Ksub * (d.W + (d.W + 1) * (d.W + 2) + 1) ≤ Ksub * (3 * d.W + 3 * (d.W + 1) * (d.W + 2) + 3) :=
      Nat.mul_le_mul_left Ksub (by
        have : 3 * (d.W + 1) * (d.W + 2) = 3 * ((d.W + 1) * (d.W + 2)) := by ring
        wr_omega)
    dsimp only [C]; wr_omega
  · have hb := zetaEval_cost_bound_unif kUnifFill Ksub Kadd Kbk d.tw d.W d.ell
    have hf' : kUnifFill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + (d.W + 1) + 3) ≤
        kUnifFill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + 2 * (d.W + 1) + 4) :=
      Nat.mul_le_mul_left kUnifFill (by wr_omega)
    have hs : Ksub * (2 * d.W + 2 * (d.W + 1) * (d.W + 2) + 2) ≤
        Ksub * (3 * d.W + 3 * (d.W + 1) * (d.W + 2) + 3) :=
      Nat.mul_le_mul_left Ksub (by
        have h1 : 2 * (d.W + 1) * (d.W + 2) = 2 * ((d.W + 1) * (d.W + 2)) := by ring
        have h2 : 3 * (d.W + 1) * (d.W + 2) = 3 * ((d.W + 1) * (d.W + 2)) := by ring
        wr_omega)
    have ha' : Kadd * (2 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 2) ≤
        Kadd * (4 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 4) :=
      Nat.mul_le_mul_left Kadd (by
        have h1 : 2 * (d.W + 1) * (d.W + 2) * (d.W + 2) = 2 * ((d.W + 1) * (d.W + 2) * (d.W + 2)) := by ring
        have h2 : 4 * (d.W + 1) * (d.W + 2) * (d.W + 2) = 4 * ((d.W + 1) * (d.W + 2) * (d.W + 2)) := by ring
        wr_omega)
    dsimp only [C]; wr_omega
  · have hb := zetaEval_cost_bound_unif kUnifFill Ksub Kadd Kbk d.tw d.W d.ell
    have hf' : kUnifFill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + 2) ≤
        kUnifFill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + 2 * (d.W + 1) + 4) :=
      Nat.mul_le_mul_left kUnifFill (by wr_omega)
    have ha' : Kadd * (2 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 2) +
        Kadd * (2 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 2) =
        Kadd * (4 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 4) := by ring
    dsimp only [C]; wr_omega

/-! ## Section 4: `zetaStepMod` -/

private lemma step_cost_linear_unif (Ke Ki n A B : ℕ) (hB : 1 ≤ B) :
    n * (Ke * A + Ki * B + 90 + 60) + 60 ≤ (Ke + Ki + 220) * (n * (A + B) + 1) := by
  have h1 : Ke * A + Ki * B + 90 + 60 ≤ (Ke + Ki + 150) * (A + B) := by
    have : (Ke + Ki + 150) * (A + B) = Ke * A + Ke * B + Ki * A + Ki * B + 150 * A + 150 * B := by ring
    have : 150 ≤ 150 * B := Nat.le_mul_of_pos_right 150 hB
    wr_omega
  have h2 := Nat.mul_le_mul_left n h1
  have h3 : n * ((Ke + Ki + 150) * (A + B)) = (Ke + Ki + 150) * (n * (A + B)) := by ring
  have h4 : (Ke + Ki + 220) * (n * (A + B) + 1) =
      (Ke + Ki + 150) * (n * (A + B)) + 70 * (n * (A + B)) + (Ke + Ki + 220) := by ring
  wr_omega

private lemma step_cost_quad_unif (Ke Ki ny nz A B : ℕ) (hB : 1 ≤ B) :
    ny * (nz * (Ke * A + Ki * B + 100 + 60) + 80 + 60) + 60 ≤
      (Ke + Ki + 360) * (ny * (nz * (A + B) + 1) + 1) := by
  have h1 : Ke * A + Ki * B + 100 + 60 ≤ (Ke + Ki + 160) * (A + B) := by
    have : (Ke + Ki + 160) * (A + B) = Ke * A + Ke * B + Ki * A + Ki * B + 160 * A + 160 * B := by ring
    have : 160 ≤ 160 * B := Nat.le_mul_of_pos_right 160 hB
    wr_omega
  have h2 : nz * (Ke * A + Ki * B + 100 + 60) + 80 + 60 ≤ (Ke + Ki + 300) * (nz * (A + B) + 1) := by
    have hm := Nat.mul_le_mul_left nz h1
    have h3 : nz * ((Ke + Ki + 160) * (A + B)) = (Ke + Ki + 160) * (nz * (A + B)) := by ring
    have h4 : (Ke + Ki + 300) * (nz * (A + B) + 1) =
        (Ke + Ki + 160) * (nz * (A + B)) + 140 * (nz * (A + B)) + (Ke + Ki + 300) := by ring
    wr_omega
  have h5 := Nat.mul_le_mul_left ny h2
  have h6 : ny * ((Ke + Ki + 300) * (nz * (A + B) + 1)) = (Ke + Ki + 300) * (ny * (nz * (A + B) + 1)) := by
    ring
  have h7 : (Ke + Ki + 360) * (ny * (nz * (A + B) + 1) + 1) =
      (Ke + Ki + 300) * (ny * (nz * (A + B) + 1)) + 60 * (ny * (nz * (A + B) + 1)) + (Ke + Ki + 360) := by
    ring
  calc ny * (nz * (Ke * A + Ki * B + 100 + 60) + 80 + 60) + 60
      ≤ (Ke + Ki + 300) * (ny * (nz * (A + B) + 1)) + 60 := by
        rw [← h6]; exact Nat.add_le_add_right h5 60
    _ ≤ (Ke + Ki + 300) * (ny * (nz * (A + B) + 1)) + 60 * (ny * (nz * (A + B) + 1)) + (Ke + Ki + 360) := by
        have : 0 ≤ 60 * (ny * (nz * (A + B) + 1)) := Nat.zero_le _
        wr_omega
    _ = (Ke + Ki + 360) * (ny * (nz * (A + B) + 1) + 1) := h7.symm

/-- Uniform-constant verification of `zetaStepMod`. -/
theorem zetaStepMod_meets_unif :
    ∃ Kapp Kleaf Kone Ktwo : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      bkProjectMod.Placed prog idx → bkSetMod.Placed prog idx →
      bkTransMod.Placed prog idx → clCoreMod.Placed prog idx →
      zetaDPMod.Placed prog idx → zetaHelpersMod.Placed prog idx →
      zetaEvalMod.Placed prog idx → zetaStepMod.Placed prog idx →
      Meets ws prog (idx "zetaStepApp") ((zetaStepAppSpec ws).withCost fun d _ =>
        Kapp * (clMaxStates d.c d.ell * (zetaEvalCost d.tw d.W d.ell +
          zetaInsBatCostCap d.tw d.W d.ell d.capTab) + 1)) ∧
      Meets ws prog (idx "zetaStepLeaf") ((zetaStepLeafSpec ws).withCost fun d _ =>
        Kleaf * (zetaEvalCost d.tw d.W d.ell + zetaInsBatCostCap d.tw d.W d.ell d.capTab + 1)) ∧
      Meets ws prog (idx "zetaStepOne") ((zetaStepOneSpec ws).withCost fun d _ =>
        Kone * (d.esY.length * (zetaEvalCost d.tw d.W d.ell +
          zetaInsBatCostCap d.tw d.W d.ell d.capTab) + 1)) ∧
      Meets ws prog (idx "zetaStepTwo") ((zetaStepTwoSpec ws).withCost fun d _ =>
        Ktwo * (d.esY.length * (d.esZ.length * (zetaEvalCost d.tw d.W d.ell +
          zetaInsBatCostCap d.tw d.W d.ell d.capTab) + 1) + 1)) := by
  obtain ⟨KeApp, KeLeaf, KeOne, KeTwo, hzeM⟩ := zetaEvalMod_meets_unif
  obtain ⟨_, _, Kins, _, hzhM⟩ := zetaHelpersMod_meets_unif
  refine ⟨KeApp + Kins + 220, KeLeaf + Kins + 220, KeOne + Kins + 220, KeTwo + Kins + 360,
    fun {ws prog idx} ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze hzs => ?_⟩
  have ⟨hApp, hLeaf, hOne, hTwo⟩ := hzeM (ws := ws) ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze
  have ⟨_, _, hins, _⟩ := hzhM (ws := ws) ha ht hbkc hbkk hcl hz hzh
  let TinsFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun tw W ell cap lq =>
    Kins * ((ell + 1) * (ell + 1) +
      lq * ((cap + 1) * (zetaIsoCost tw W + (ell + 1) * (ell + 1) + bkStateWords tw W + 1)) + 1)
  have hTins_mono : ∀ tw W ell cap l1 l2, l1 ≤ l2 → TinsFn tw W ell cap l1 ≤ TinsFn tw W ell cap l2 :=
    fun _ _ _ _ _ _ hle =>
      Nat.mul_le_mul_left Kins (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) 1)
  have hmAppB := zetaStepAppBody_meets
    (Teval := fun tw W ell => KeApp * zetaEvalCost tw W ell) (Tins := TinsFn)
    (hzs "zetaStepAppBody" (fun i => zetaStepAppBody (i "zetaEvalAppOne") (i "zetaInsertBatch"))
      (List.Mem.head _)) hApp hins hTins_mono
  have hmApp := zetaStepApp_meets
    (Tbody := fun tw W ell cap => KeApp * zetaEvalCost tw W ell + TinsFn tw W ell cap (bkMaxStates tw W) + 90)
    (hzs "zetaStepApp" (fun i => zetaStepApp (i "zetaStepAppBody"))
      (List.Mem.tail _ (List.Mem.head _))) hmAppB
  have hmLeaf := zetaStepLeaf_meets
    (Teval := fun tw W ell => KeLeaf * zetaEvalCost tw W ell) (Tins := TinsFn)
    (hzs "zetaStepLeaf" (fun i => zetaStepLeaf (i "zetaEvalLeaf") (i "zetaInsertBatch"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hLeaf hins hTins_mono
  have hmOneB := zetaStepOneBody_meets
    (Teval := fun tw W ell => KeOne * zetaEvalCost tw W ell) (Tins := TinsFn)
    (hzs "zetaStepOneBody" (fun i => zetaStepOneBody (i "zetaEvalOneCand") (i "zetaInsertBatch"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hOne hins hTins_mono
  have hmOne := zetaStepOne_meets
    (Tbody := fun tw W ell cap => KeOne * zetaEvalCost tw W ell + TinsFn tw W ell cap (bkMaxStates tw W) + 90)
    (hzs "zetaStepOne" (fun i => zetaStepOne (i "zetaStepOneBody"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) hmOneB
  have hmTwoIB := zetaStepTwoInnerBody_meets
    (Teval := fun tw W ell => KeTwo * zetaEvalCost tw W ell) (Tins := TinsFn)
    (hzs "zetaStepTwoInnerBody" (fun i => zetaStepTwoInnerBody (i "zetaEvalTwoCand") (i "zetaInsertBatch"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))))) hTwo hins hTins_mono
  have hmTwoIn := zetaStepTwoInner_meets
    (Tbody := fun tw W ell cap => KeTwo * zetaEvalCost tw W ell + TinsFn tw W ell cap (bkMaxStates tw W) + 100)
    (hzs "zetaStepTwoInner" (fun i => zetaStepTwoInner (i "zetaStepTwoInnerBody"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))))) hmTwoIB
  let TinFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun tw W ell cap lz =>
    lz * (KeTwo * zetaEvalCost tw W ell + TinsFn tw W ell cap (bkMaxStates tw W) + 100 + 60) + 80
  have hmTwo := zetaStepTwo_meets (Tinner := TinFn)
    (hzs "zetaStepTwo" (fun i => zetaStepTwo (i "zetaStepTwoInner"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) hmTwoIn
  refine ⟨hmApp.withCost_mono fun d _ =>
            step_cost_linear_unif KeApp Kins (clMaxStates d.c d.ell)
              (zetaEvalCost d.tw d.W d.ell) (zetaInsBatCostCap d.tw d.W d.ell d.capTab)
              (zetaInsBatCostCap_pos d.tw d.W d.ell d.capTab),
          hmLeaf.withCost_mono fun d _ => by
            have := step_cost_linear_unif KeLeaf Kins 1
              (zetaEvalCost d.tw d.W d.ell) (zetaInsBatCostCap d.tw d.W d.ell d.capTab)
              (zetaInsBatCostCap_pos d.tw d.W d.ell d.capTab)
            simp only [Nat.one_mul] at this
            exact le_trans (by wr_omega : KeLeaf * zetaEvalCost d.tw d.W d.ell +
                Kins * zetaInsBatCostCap d.tw d.W d.ell d.capTab + 80 ≤
                KeLeaf * zetaEvalCost d.tw d.W d.ell +
                Kins * zetaInsBatCostCap d.tw d.W d.ell d.capTab + 90 + 60 + 60) this,
          hmOne.withCost_mono fun d _ =>
            step_cost_linear_unif KeOne Kins d.esY.length
              (zetaEvalCost d.tw d.W d.ell) (zetaInsBatCostCap d.tw d.W d.ell d.capTab)
              (zetaInsBatCostCap_pos d.tw d.W d.ell d.capTab),
          hmTwo.withCost_mono fun d _ =>
            step_cost_quad_unif KeTwo Kins d.esY.length d.esZ.length
              (zetaEvalCost d.tw d.W d.ell) (zetaInsBatCostCap d.tw d.W d.ell d.capTab)
              (zetaInsBatCostCap_pos d.tw d.W d.ell d.capTab)⟩

end MinorDecomp.Dyn
