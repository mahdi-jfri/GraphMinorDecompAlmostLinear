module

public import MinorDecomp.Dyn.WramBKEval
public import MinorDecomp.Dyn.WramDynOpsUnifBk2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform-Constant Verification of BK Transition Module (`WramDynOpsUnifBk3`)

Lifts `bkTransMod` (`"bkEval"`) to a uniform-constant `Meets` statement (constant quantified
before word size, program, and placement), using the underlying `*_meets` theorems directly.
-/

public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

private theorem bkCheckValidWrap_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f validP : ℕ},
      prog.procs[f]? = some (bkCheckValidWrap validP) →
      Meets ws prog validP ((bkCheckValidSpec ws).withCost fun (buf, tw, W, b) _ =>
        let m := buf.getD 0 0
        K * (m * m + m * (W + (tw + 1) * (tw + 1) + 1) + b * (m + 1) + 1)) →
      Meets ws prog f ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ =>
        let M := bkMaxNodes W
        K' * (M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1)) := by
  refine ⟨K + 80, fun hp hK => ?_⟩
  have hmono : ∀ m1 m2 tw W b, m1 ≤ m2 →
      K * (m1 * m1 + m1 * (W + (tw + 1) * (tw + 1) + 1) + b * (m1 + 1) + 1) ≤
      K * (m2 * m2 + m2 * (W + (tw + 1) * (tw + 1) + 1) + b * (m2 + 1) + 1) :=
    fun m1 m2 tw W b h => by
      apply Nat.mul_le_mul_left
      have h1 := Nat.mul_le_mul h h
      have h2 := Nat.mul_le_mul_right (W + (tw + 1) * (tw + 1) + 1) h
      have h3 := Nat.mul_le_mul_left b (show m1 + 1 ≤ m2 + 1 by wr_omega)
      wr_omega
  have hm := bkCheckValidWrap_meets
    (Tv := fun m tw W b => K * (m * m + m * (W + (tw + 1) * (tw + 1) + 1) + b * (m + 1) + 1))
    hp hK hmono
  refine hm.withCost_mono fun (_, tw, W, b) _ => ?_
  dsimp only
  wr_set T := bkMaxNodes W * bkMaxNodes W + bkMaxNodes W * (W + (tw + 1) * (tw + 1) + 1) +
    b * (bkMaxNodes W + 1) + 1
  have h80 : 80 ≤ 80 * T := Nat.le_mul_of_pos_right 80 (by dsimp only [T]; wr_omega)
  have hsum : (K + 80) * T = K * T + 80 * T := by ring
  wr_omega

private theorem bkJoinSameWrap_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f joinP : ℕ},
      prog.procs[f]? = some (bkJoinSameWrap joinP) →
      Meets ws prog joinP ((bkJoinSameSpec ws).withCost fun (bufY, bufZ, bufB, tw, W) _ =>
        K * ((bufY.getD 0 0 + bufZ.getD 0 0 + bufB.getD 0 0) *
          (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1)) →
      Meets ws prog f ((bkJoinSameWrapSpec ws).withCost fun (_, _, _, tw, W) _ =>
        K' * (bkMaxNodes W * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1)) := by
  refine ⟨3 * K + 90, fun hp hK => ?_⟩
  have hm := bkJoinSameWrap_meets
    (Tj := fun s tw W => K * (s * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1))
    hp hK (fun m1 m2 tw W h => Nat.mul_le_mul_left K (by
      have := Nat.mul_le_mul_right (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) h; wr_omega))
  refine hm.withCost_mono fun (_, _, _, tw, W) _ => ?_
  dsimp only
  wr_set S := W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1
  wr_set T := bkMaxNodes W * S + 1
  have h1 : 3 * bkMaxNodes W * S + 1 ≤ 3 * T := by
    have : 3 * bkMaxNodes W * S = 3 * (bkMaxNodes W * S) := by ring
    dsimp only [T]; wr_omega
  have hK1 : K * (3 * bkMaxNodes W * S + 1) ≤ 3 * K * T := by
    calc K * (3 * bkMaxNodes W * S + 1) ≤ K * (3 * T) := Nat.mul_le_mul_left K h1
      _ = 3 * K * T := by ring
  have h90 : 90 ≤ 90 * T := Nat.le_mul_of_pos_right 90 (by dsimp only [T]; wr_omega)
  have hsum : (3 * K + 90) * T = 3 * K * T + 90 * T := by ring
  wr_omega

private theorem bkCheckZStep_unif (K5 K6 K7 K8 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f validWrapP joinWrapP projP hasLeP : ℕ},
      prog.procs[f]? = some (bkCheckZStep validWrapP joinWrapP projP hasLeP) →
      Meets ws prog validWrapP ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ =>
        let M := bkMaxNodes W; K5 * (M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1)) →
      Meets ws prog joinWrapP ((bkJoinSameWrapSpec ws).withCost fun (_, _, _, tw, W) _ =>
        K6 * (bkMaxNodes W * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1)) →
      Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); K7 * (M * (R + 1) * (R + 1))) →
      Meets ws prog hasLeP ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        K8 * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) →
      Meets ws prog f ((bkCheckZStepSpec ws).withCost fun ⟨tw, W, _, _, _, B, _, qs2, _⟩ _ =>
        K * bkCheckZStepCost tw W B.card qs2.length) := by
  refine ⟨K5 + K6 + K7 + K8 + 80, fun hp hK5 hK6 hK7 hK8 => ?_⟩
  have hm := bkCheckZStep_meets
    (Tv := fun tw W b => K5 * (let M := bkMaxNodes W; M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1))
    (Tj := fun tw W => K6 * (bkMaxNodes W * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1))
    (Tpr := fun tw W => K7 * (let M := bkMaxNodes W; let R := M * (2 * tw + 3); M * (R + 1) * (R + 1)))
    (Tle := fun tw W n => K8 * (let M := bkMaxNodes W; (n + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1)))
    hp hK5 hK6 hK7 hK8
  refine hm.withCost_mono fun ⟨tw, W, _, _, _, B, _, qs2, _⟩ _ => ?_
  dsimp only
  wr_set M := bkMaxNodes W
  wr_set S := bkCheckZStepCost tw W B.card qs2.length
  have hS_pos : 1 ≤ S := by dsimp only [S, bkCheckZStepCost]; wr_omega
  have hv_le : M * M + M * (W + (tw + 1) * (tw + 1) + 1) + B.card * (M + 1) + 1 ≤ S :=
    bkCheckValid_le_stepCost tw W B.card qs2.length
  have hj_le : M * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1 ≤ S := by
    dsimp only [S, bkCheckZStepCost, M]; wr_omega
  have hpr_le : M * (M * (2 * tw + 3) + 1) * (M * (2 * tw + 3) + 1) ≤ S := by
    dsimp only [S, bkCheckZStepCost, M]; wr_omega
  have hle_le : (qs2.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) ≤ S := by
    dsimp only [S, bkCheckZStepCost, M]; wr_omega
  have c5 := Nat.mul_le_mul_left K5 hv_le
  have c6 := Nat.mul_le_mul_left K6 hj_le
  have c7 := Nat.mul_le_mul_left K7 hpr_le
  have c8 := Nat.mul_le_mul_left K8 hle_le
  have c0 : 80 ≤ 80 * S := Nat.le_mul_of_pos_right 80 hS_pos
  have hsum : (K5 + K6 + K7 + K8 + 80) * S = K5 * S + K6 * S + K7 * S + K8 * S + 80 * S := by ring
  wr_omega

private theorem bkCheckZ_unif (K1 K2 K3 K4 K5 K9 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ},
      prog.procs[f]? = some (bkCheckZ copySliceP fillP seqBoundsP loadSeqsP stepP odoP) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K1 * (x.2.2.2.2 + 1)) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K2 * (x.1.length + 1)) →
      Meets ws prog seqBoundsP ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ =>
        K3 * (m * (tw + 1) + 1)) →
      Meets ws prog loadSeqsP ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ =>
        K4 * (m * (tw + 1) + 1)) →
      Meets ws prog stepP ((bkCheckZStepSpec ws).withCost fun ⟨tw, W, _, _, _, B, _, qs2, _⟩ _ =>
        K5 * bkCheckZStepCost tw W B.card qs2.length) →
      Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => K9 * (x.1.length + 1)) →
      Meets ws prog f ((bkCheckZSpec ws).withCost fun ⟨tw, W, _, _, B, _, qs2, _⟩ _ =>
        K * bkCheckZCost tw W B.card qs2.length) := by
  refine ⟨K1 + K2 + K3 + K4 + K5 + K9 + 300, fun hp hK1 hK2 hK3 hK4 hK5 hK9 => ?_⟩
  have hm := bkCheckZ_meets
    (Tcs := fun n => K1 * (n + 1)) (Tfill := fun n => K2 * (n + 1))
    (Tsb := fun tw m => K3 * (m * (tw + 1) + 1)) (Tls := fun tw m => K4 * (m * (tw + 1) + 1))
    (Tstep := fun tw W b len2 => K5 * bkCheckZStepCost tw W b len2)
    (Todo := fun n => K9 * (n + 1))
    hp hK1 hK2 hK3 hK4 hK5 hK9
    (fun a b h => Nat.mul_le_mul_left K2 (by wr_omega))
    (fun tw m1 m2 h => Nat.mul_le_mul_left K3 (by have := Nat.mul_le_mul_right (tw + 1) h; wr_omega))
    (fun tw m1 m2 h => Nat.mul_le_mul_left K4 (by have := Nat.mul_le_mul_right (tw + 1) h; wr_omega))
    (fun a b h => Nat.mul_le_mul_left K9 (by wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, _, _, B, _, qs2, _⟩ _ => ?_
  dsimp only [bkCheckZCost]
  wr_set M := bkMaxNodes W
  wr_set P := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
  wr_set S := bkCheckZStepCost tw W B.card qs2.length
  have hP_pos : 1 ≤ P := Nat.pow_pos (by positivity)
  have hS_pos : 1 ≤ S := by dsimp only [S, bkCheckZStepCost]; wr_omega
  have hseq_le : M * (2 * tw + 4) + 1 ≤ S := by
    have := bkMaxNodes_mul_seq_le_stateWords tw W; dsimp only [S, bkCheckZStepCost, M]; wr_omega
  have htw1_le : M * (tw + 1) + 1 ≤ S := by
    have := bkMaxNodes_mul_tw1_le_stateWords tw W; dsimp only [S, bkCheckZStepCost, M]; wr_omega
  have hstW_le : bkStateWords tw W + 1 ≤ S := by dsimp only [S, bkCheckZStepCost, M]; wr_omega
  have hK1_le : K1 * (bkStateWords tw W + 1) ≤ K1 * (P * S) :=
    Nat.mul_le_mul_left K1 (le_trans hstW_le (Nat.le_mul_of_pos_left S hP_pos))
  have hK2_le : K2 * (M * (2 * tw + 4) + 1) ≤ K2 * (P * S) :=
    Nat.mul_le_mul_left K2 (le_trans hseq_le (Nat.le_mul_of_pos_left S hP_pos))
  have hK3_le : K3 * (M * (tw + 1) + 1) ≤ K3 * (P * S) :=
    Nat.mul_le_mul_left K3 (le_trans htw1_le (Nat.le_mul_of_pos_left S hP_pos))
  have hstep_le : K4 * (M * (tw + 1) + 1) + K5 * S + K9 * (M * (2 * tw + 4) + 1) + 120 ≤
      (K4 + K5 + K9 + 120) * S := by
    have c4 := Nat.mul_le_mul_left K4 htw1_le
    have c9 := Nat.mul_le_mul_left K9 hseq_le
    have c0 : 120 ≤ 120 * S := Nat.le_mul_of_pos_right 120 hS_pos
    have hsum : (K4 + K5 + K9 + 120) * S = K4 * S + K5 * S + K9 * S + 120 * S := by ring
    wr_omega
  have hPstep : P * (K4 * (M * (tw + 1) + 1) + K5 * S + K9 * (M * (2 * tw + 4) + 1) + 120) ≤
      (K4 + K5 + K9 + 120) * (P * S) := by
    calc P * _ ≤ P * ((K4 + K5 + K9 + 120) * S) := Nat.mul_le_mul_left P hstep_le
      _ = (K4 + K5 + K9 + 120) * (P * S) := by ring
  have h160 : 160 ≤ 180 * (P * S) := by have : 1 ≤ P * S := Nat.mul_pos hP_pos hS_pos; wr_omega
  have htot : (K1 + K2 + K3 + K4 + K5 + K9 + 300) * (P * S) =
      K1 * (P * S) + K2 * (P * S) + K3 * (P * S) +
      (K4 + K5 + K9 + 120) * (P * S) + 180 * (P * S) := by ring
  wr_omega

private theorem bkCheckYZStep_unif (K5 K6 K7 K8 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f validWrapP projP hasLeP checkZP : ℕ},
      prog.procs[f]? = some (bkCheckYZStep validWrapP projP hasLeP checkZP) →
      Meets ws prog validWrapP ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ =>
        let M := bkMaxNodes W; K5 * (M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1)) →
      Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); K6 * (M * (R + 1) * (R + 1))) →
      Meets ws prog hasLeP ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        K7 * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) →
      Meets ws prog checkZP ((bkCheckZSpec ws).withCost fun ⟨tw, W, _, _, B, _, qs2, _⟩ _ =>
        K8 * bkCheckZCost tw W B.card qs2.length) →
      Meets ws prog f ((bkCheckYZStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, qs1, _, qs2, _⟩ _ =>
        K * (bkCheckZCost tw W B.card qs2.length + bkCheckZStepCost tw W B.card qs1.length)) := by
  refine ⟨K5 + K6 + K7 + K8 + 100, fun hp hK5 hK6 hK7 hK8 => ?_⟩
  have hm := bkCheckYZStep_meets
    (Tv := fun tw W b => K5 * (let M := bkMaxNodes W; M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1))
    (Tpr := fun tw W => K6 * (let M := bkMaxNodes W; let R := M * (2 * tw + 3); M * (R + 1) * (R + 1)))
    (Tle := fun tw W n => K7 * (let M := bkMaxNodes W; (n + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1)))
    (Tz := fun tw W b n => K8 * bkCheckZCost tw W b n)
    hp hK5 hK6 hK7 hK8
  refine hm.withCost_mono fun ⟨tw, W, _, _, B, _, _, qs1, _, qs2, _⟩ _ => ?_
  dsimp only
  wr_set M := bkMaxNodes W
  wr_set S1 := bkCheckZStepCost tw W B.card qs1.length
  wr_set ZC := bkCheckZCost tw W B.card qs2.length
  wr_set S := ZC + S1
  have hS1_pos : 1 ≤ S1 := by dsimp only [S1, bkCheckZStepCost]; wr_omega
  have hS_pos : 1 ≤ S := by wr_omega
  have hv_le : M * M + M * (W + (tw + 1) * (tw + 1) + 1) + B.card * (M + 1) + 1 ≤ S :=
    le_trans (bkCheckValid_le_stepCost tw W B.card qs1.length) (by wr_omega)
  have hpr_le : M * (M * (2 * tw + 3) + 1) * (M * (2 * tw + 3) + 1) ≤ S := by
    dsimp only [S, S1, bkCheckZStepCost, M]; wr_omega
  have hle_le : (qs1.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) ≤ S := by
    dsimp only [S, S1, bkCheckZStepCost, M]; wr_omega
  have c5 := Nat.mul_le_mul_left K5 hv_le
  have c6 := Nat.mul_le_mul_left K6 hpr_le
  have c7 := Nat.mul_le_mul_left K7 hle_le
  have c8 := Nat.mul_le_mul_left K8 (show ZC ≤ S by wr_omega)
  have c0 : 100 ≤ 100 * S := Nat.le_mul_of_pos_right 100 hS_pos
  have hsum : (K5 + K6 + K7 + K8 + 100) * S = K5 * S + K6 * S + K7 * S + K8 * S + 100 * S := by ring
  wr_omega

private theorem bkCheckYZ_unif (K1 K2 K3 K4 K5 K9 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f copySliceP fillP seqBoundsP loadSeqsP stepP odoP : ℕ},
      prog.procs[f]? = some (bkCheckYZ copySliceP fillP seqBoundsP loadSeqsP stepP odoP) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K1 * (x.2.2.2.2 + 1)) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K2 * (x.1.length + 1)) →
      Meets ws prog seqBoundsP ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ =>
        K3 * (m * (tw + 1) + 1)) →
      Meets ws prog loadSeqsP ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ =>
        K4 * (m * (tw + 1) + 1)) →
      Meets ws prog stepP ((bkCheckYZStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, qs1, _, qs2, _⟩ _ =>
        K5 * (bkCheckZCost tw W B.card qs2.length + bkCheckZStepCost tw W B.card qs1.length)) →
      Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => K9 * (x.1.length + 1)) →
      Meets ws prog f ((bkCheckYZSpec ws).withCost fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ _ =>
        K * bkCheckYZCost tw W B.card qs1.length qs2.length) := by
  refine ⟨K1 + K2 + K3 + K4 + K5 + K9 + 320, fun hp hK1 hK2 hK3 hK4 hK5 hK9 => ?_⟩
  have hm := bkCheckYZ_meets
    (Tcs := fun n => K1 * (n + 1)) (Tfill := fun n => K2 * (n + 1))
    (Tsb := fun tw m => K3 * (m * (tw + 1) + 1)) (Tls := fun tw m => K4 * (m * (tw + 1) + 1))
    (Tstep := fun tw W b len1 len2 => K5 * (bkCheckZCost tw W b len2 + bkCheckZStepCost tw W b len1))
    (Todo := fun n => K9 * (n + 1))
    hp hK1 hK2 hK3 hK4 hK5 hK9
    (fun a b h => Nat.mul_le_mul_left K2 (by wr_omega))
    (fun tw m1 m2 h => Nat.mul_le_mul_left K3 (by have := Nat.mul_le_mul_right (tw + 1) h; wr_omega))
    (fun tw m1 m2 h => Nat.mul_le_mul_left K4 (by have := Nat.mul_le_mul_right (tw + 1) h; wr_omega))
    (fun a b h => Nat.mul_le_mul_left K9 (by wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ _ => ?_
  dsimp only [bkCheckYZCost]
  wr_set M := bkMaxNodes W
  wr_set P := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
  wr_set S1 := bkCheckZStepCost tw W B.card qs1.length
  wr_set ZC := bkCheckZCost tw W B.card qs2.length
  wr_set S := ZC + S1
  have hP_pos : 1 ≤ P := Nat.pow_pos (by positivity)
  have hS1_pos : 1 ≤ S1 := by dsimp only [S1, bkCheckZStepCost]; wr_omega
  have hS_pos : 1 ≤ S := by wr_omega
  have hseq_le : M * (2 * tw + 4) + 1 ≤ S := by
    have := bkMaxNodes_mul_seq_le_stateWords tw W; dsimp only [S, S1, bkCheckZStepCost, M]; wr_omega
  have htw1_le : M * (tw + 1) + 1 ≤ S := by
    have := bkMaxNodes_mul_tw1_le_stateWords tw W; dsimp only [S, S1, bkCheckZStepCost, M]; wr_omega
  have hstW_le : bkStateWords tw W + 1 ≤ S := by dsimp only [S, S1, bkCheckZStepCost, M]; wr_omega
  have hK1_le : K1 * (bkStateWords tw W + 1) ≤ K1 * (P * S) :=
    Nat.mul_le_mul_left K1 (le_trans hstW_le (Nat.le_mul_of_pos_left S hP_pos))
  have hK2_le : K2 * (M * (2 * tw + 4) + 1) ≤ K2 * (P * S) :=
    Nat.mul_le_mul_left K2 (le_trans hseq_le (Nat.le_mul_of_pos_left S hP_pos))
  have hK3_le : K3 * (M * (tw + 1) + 1) ≤ K3 * (P * S) :=
    Nat.mul_le_mul_left K3 (le_trans htw1_le (Nat.le_mul_of_pos_left S hP_pos))
  have hstep_le : K4 * (M * (tw + 1) + 1) + K5 * S + K9 * (M * (2 * tw + 4) + 1) + 120 ≤
      (K4 + K5 + K9 + 120) * S := by
    have c4 := Nat.mul_le_mul_left K4 htw1_le
    have c9 := Nat.mul_le_mul_left K9 hseq_le
    have c0 : 120 ≤ 120 * S := Nat.le_mul_of_pos_right 120 hS_pos
    have hsum : (K4 + K5 + K9 + 120) * S = K4 * S + K5 * S + K9 * S + 120 * S := by ring
    wr_omega
  have hPstep : P * (K4 * (M * (tw + 1) + 1) + K5 * S + K9 * (M * (2 * tw + 4) + 1) + 120) ≤
      (K4 + K5 + K9 + 120) * (P * S) := by
    calc P * _ ≤ P * ((K4 + K5 + K9 + 120) * S) := Nat.mul_le_mul_left P hstep_le
      _ = (K4 + K5 + K9 + 120) * (P * S) := by ring
  have h180 : 180 ≤ 200 * (P * S) := by have : 1 ≤ P * S := Nat.mul_pos hP_pos hS_pos; wr_omega
  have htot : (K1 + K2 + K3 + K4 + K5 + K9 + 320) * (P * S) =
      K1 * (P * S) + K2 * (P * S) + K3 * (P * S) +
      (K4 + K5 + K9 + 120) * (P * S) + 200 * (P * S) := by ring
  wr_omega

private theorem bkCheckCand_unif (K1 K2 K3 K4 K5 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f validWrapP edgesCovP projP hasLeP checkYZP : ℕ},
      prog.procs[f]? = some (bkCheckCand validWrapP edgesCovP projP hasLeP checkYZP) →
      Meets ws prog validWrapP ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ =>
        let M := bkMaxNodes W; K1 * (M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1)) →
      Meets ws prog edgesCovP ((bkEdgesCovSpec ws).withCost fun (buf, _, _, b, _) _ =>
        K2 * (b * b * (buf.getD 0 0 + 1) + b + 1)) →
      Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); K3 * (M * (R + 1) * (R + 1))) →
      Meets ws prog hasLeP ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        K4 * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) →
      Meets ws prog checkYZP ((bkCheckYZSpec ws).withCost fun ⟨tw, W, _, B, _, _, qs1, _, qs2, _⟩ _ =>
        K5 * bkCheckYZCost tw W B.card qs1.length qs2.length) →
      Meets ws prog f ((bkCheckCandSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, qs1, _, qs2, _⟩ _ =>
        K * bkCheckCandCost tw W B.card qs1.length qs2.length) := by
  refine ⟨K1 + 2 * K2 + K3 + K4 + K5 + 140, fun hp hK1 hK2 hK3 hK4 hK5 => ?_⟩
  have hm := bkCheckCand_meets
    (Tv := fun tw W b => let M := bkMaxNodes W; K1 * (M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1))
    (Te := fun b m => K2 * (b * b * (m + 1) + b + 1))
    (Tpr := fun tw W => let M := bkMaxNodes W; let R := M * (2 * tw + 3); K3 * (M * (R + 1) * (R + 1)))
    (Tle := fun tw W len => let M := bkMaxNodes W; K4 * ((len + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1)))
    (Tyz := fun tw W b len1 len2 => K5 * bkCheckYZCost tw W b len1 len2)
    hp hK1 hK2 hK3 hK4 hK5
    (fun b m1 m2 h => Nat.mul_le_mul_left K2 (by
      have := Nat.mul_le_mul_left (b * b) (show m1 + 1 ≤ m2 + 1 by wr_omega); wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, _, _, B, _, _, _, qs1, _, qs2, _⟩ _ => ?_
  dsimp only [bkCheckCandCost, bkCheckYZCost]
  wr_set M := bkMaxNodes W
  wr_set P := ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
  wr_set S1 := bkCheckZStepCost tw W B.card qs1.length
  wr_set ZC := bkCheckZCost tw W B.card qs2.length
  wr_set YZ := P * (ZC + S1)
  wr_set C := YZ + B.card * B.card * (M + 1)
  have hP_pos : 1 ≤ P := Nat.pow_pos (by positivity)
  have hS1_le_YZ : S1 ≤ YZ := le_trans (by wr_omega : S1 ≤ ZC + S1) (Nat.le_mul_of_pos_left _ hP_pos)
  have hC_pos : 1 ≤ C := by
    have : 1 ≤ S1 := by dsimp only [S1, bkCheckZStepCost]; wr_omega
    wr_omega
  have hv_le : M * M + M * (W + (tw + 1) * (tw + 1) + 1) + B.card * (M + 1) + 1 ≤ C :=
    le_trans (bkCheckValid_le_stepCost tw W B.card qs1.length) (by wr_omega)
  have hpr_le : M * (M * (2 * tw + 3) + 1) * (M * (2 * tw + 3) + 1) ≤ C := by
    have : M * (M * (2 * tw + 3) + 1) * (M * (2 * tw + 3) + 1) ≤ S1 := by
      dsimp only [S1, bkCheckZStepCost, M]; wr_omega
    wr_omega
  have hle_le : (qs1.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) ≤ C := by
    have : (qs1.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) ≤ S1 := by
      dsimp only [S1, bkCheckZStepCost, M]; wr_omega
    wr_omega
  have he_le : B.card * B.card * (M + 1) + B.card + 1 ≤ 2 * C := by
    have hB_le : B.card ≤ B.card * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
    have hB_le_S1 : B.card * (M + 1) + 1 ≤ S1 := by dsimp only [S1, bkCheckZStepCost, M]; wr_omega
    wr_omega
  have c1 := Nat.mul_le_mul_left K1 hv_le
  have c2 : K2 * (B.card * B.card * (M + 1) + B.card + 1) ≤ 2 * K2 * C := by
    calc K2 * _ ≤ K2 * (2 * C) := Nat.mul_le_mul_left K2 he_le
      _ = 2 * K2 * C := by ring
  have c3 := Nat.mul_le_mul_left K3 hpr_le
  have c4 := Nat.mul_le_mul_left K4 hle_le
  have c5 := Nat.mul_le_mul_left K5 (show YZ ≤ C by wr_omega)
  have c0 : 140 ≤ 140 * C := Nat.le_mul_of_pos_right 140 hC_pos
  have hsum : (K1 + 2 * K2 + K3 + K4 + K5 + 140) * C =
      K1 * C + 2 * K2 * C + K3 * C + K4 * C + K5 * C + 140 * C := by ring
  wr_omega

private theorem bkEnumStep_unif (K3 K4 K5 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f checkCandP projP insertP : ℕ},
      prog.procs[f]? = some (bkEnumStep checkCandP projP insertP) →
      Meets ws prog checkCandP ((bkCheckCandSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, qs1, _, qs2, _⟩ _ =>
        K3 * bkCheckCandCost tw W B.card qs1.length qs2.length) →
      Meets ws prog projP ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); K4 * (M * (R + 1) * (R + 1))) →
      Meets ws prog insertP ((bkSetInsertSpec ws).withCost fun ⟨tw, W, qs, _, _⟩ _ =>
        let M := bkMaxNodes W
        K5 * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) +
          bkStateWords tw W + 1)) →
      Meets ws prog f ((bkEnumStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _, _⟩ _ =>
        K * bkEnumStepCost tw W B.card qs1.length qs2.length) := by
  refine ⟨K3 + K4 + K5 + 80, fun hp hK3 hK4 hK5 => ?_⟩
  have hm := bkEnumStep_meets
    (Tcc := fun tw W b l1 l2 => K3 * bkCheckCandCost tw W b l1 l2)
    (Tpr := fun tw W => K4 * (let M := bkMaxNodes W; let R := M * (2 * tw + 3); M * (R + 1) * (R + 1)))
    (Tins := fun tw W n => K5 * (let M := bkMaxNodes W;
      (n + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) + bkStateWords tw W + 1))
    hp hK3 hK4 hK5
    (fun tw W l1 l2 hl => Nat.mul_le_mul_left K5 (by
      dsimp only
      have := Nat.mul_le_mul_right ((bkMaxNodes W) ^ (bkMaxNodes W) *
        (bkMaxNodes W * (W + (tw + 1) * (tw + 1) + 1) + 1) + bkMaxNodes W + 1) (show l1 + 1 ≤ l2 + 1 by wr_omega)
      wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _, _⟩ _ => ?_
  dsimp only [bkEnumStepCost]
  wr_set M := bkMaxNodes W
  wr_set S := bkCheckCandCost tw W B.card qs1.length qs2.length +
    (bkMaxStates tw W + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) +
    bkStateWords tw W + 1
  have hS_pos : 1 ≤ S := by wr_omega
  have hpr_le : M * (M * (2 * tw + 3) + 1) * (M * (2 * tw + 3) + 1) ≤ S := by
    have h1 : M * (M * (2 * tw + 3) + 1) * (M * (2 * tw + 3) + 1) ≤ bkCheckZStepCost tw W B.card qs2.length := by
      unfold bkCheckZStepCost; dsimp only [M]; wr_omega
    have h2 : bkCheckZStepCost tw W B.card qs2.length ≤ bkCheckCandCost tw W B.card qs1.length qs2.length := by
      unfold bkCheckCandCost bkCheckYZCost bkCheckZCost
      have hpos : 1 ≤ ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ bkMaxNodes W := Nat.one_le_pow _ _ (by positivity)
      have h2a := Nat.le_mul_of_pos_left (bkCheckZStepCost tw W B.card qs2.length) hpos
      have h2b := Nat.le_mul_of_pos_left
        (((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ bkMaxNodes W * bkCheckZStepCost tw W B.card qs2.length +
          bkCheckZStepCost tw W B.card qs1.length) hpos
      wr_omega
    wr_omega
  have c3 := Nat.mul_le_mul_left K3 (show bkCheckCandCost tw W B.card qs1.length qs2.length ≤ S by wr_omega)
  have c4 := Nat.mul_le_mul_left K4 hpr_le
  have c5 := Nat.mul_le_mul_left K5 (show (bkMaxStates tw W + 1) *
    (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) + bkStateWords tw W + 1 ≤ S by wr_omega)
  have c0 : 80 ≤ 80 * S := Nat.le_mul_of_pos_right 80 hS_pos
  have hsum : (K3 + K4 + K5 + 80) * S = K3 * S + K4 * S + K5 * S + 80 * S := by ring
  wr_omega

private theorem bkEnumSize_unif (K1 K2 K3 K6 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f fillP odoBoundsP enumStepP odoP : ℕ},
      prog.procs[f]? = some (bkEnumSize fillP odoBoundsP enumStepP odoP) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)) →
      Meets ws prog odoBoundsP ((bkFillOdoBoundsSpec ws).withCost fun (tw, W, _, m) _ =>
        K2 * (m * (bkNodeWords tw W + 1) + 1)) →
      Meets ws prog enumStepP ((bkEnumStepSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _, _⟩ _ =>
        K3 * bkEnumStepCost tw W B.card qs1.length qs2.length) →
      Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => K6 * (x.1.length + 1)) →
      Meets ws prog f ((bkEnumSizeSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _⟩ _ =>
        K * bkEnumSizeCost tw W B.card qs1.length qs2.length) := by
  refine ⟨K1 + 2 * K2 + K3 + K6 + 300, fun hp hK1 hK2 hK3 hK6 => ?_⟩
  have hm := bkEnumSize_meets
    (Tfill := fun n => K1 * (n + 1))
    (Tob := fun tw W m => K2 * (m * (bkNodeWords tw W + 1) + 1))
    (Tstep := fun tw W b l1 l2 => K3 * bkEnumStepCost tw W b l1 l2)
    (Todo := fun n => K6 * (n + 1))
    hp hK1 hK2 hK3 hK6
    (fun tw W m1 m2 h => Nat.mul_le_mul_left K2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1))
    (fun a b h => Nat.mul_le_mul_left K6 (by wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _⟩ _ => ?_
  dsimp only [bkEnumSizeCost]
  wr_set M := bkMaxNodes W
  wr_set P := ((M + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ M
  wr_set S := bkEnumStepCost tw W B.card qs1.length qs2.length
  have hP_pos : 1 ≤ P := Nat.one_le_pow _ _ (by positivity)
  have hS_pos : 1 ≤ S := by dsimp only [S, bkEnumStepCost]; wr_omega
  have hstW_le_S : bkStateWords tw W + 1 ≤ S := by dsimp only [S, bkEnumStepCost]; wr_omega
  have hcap_le_S : M * bkNodeWords tw W + 1 ≤ S := by
    have : M * bkNodeWords tw W ≤ bkStateWords tw W := by unfold bkStateWords; dsimp only [M]; wr_omega
    wr_omega
  have hfill_le : K1 * (bkStateWords tw W + 1) ≤ K1 * (P * S) :=
    Nat.mul_le_mul_left K1 (le_trans hstW_le_S (Nat.le_mul_of_pos_left S hP_pos))
  have hob_le : K2 * (M * (bkNodeWords tw W + 1) + 1) ≤ 2 * K2 * (P * S) := by
    have h1 : M * (bkNodeWords tw W + 1) + 1 ≤ 2 * S := by
      have : M * (bkNodeWords tw W + 1) = M * bkNodeWords tw W + M := by ring
      have : M ≤ M * bkNodeWords tw W := Nat.le_mul_of_pos_right M (by unfold bkNodeWords; wr_omega)
      wr_omega
    have h2 : 2 * S ≤ 2 * (P * S) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left S hP_pos)
    have h3 := Nat.mul_le_mul_left K2 (le_trans h1 h2)
    have h4 : K2 * (2 * (P * S)) = 2 * K2 * (P * S) := by ring
    wr_omega
  have hstep_le : K3 * S + K6 * (M * bkNodeWords tw W + 1) + 100 ≤ (K3 + K6 + 100) * S := by
    have c6 := Nat.mul_le_mul_left K6 hcap_le_S
    have c0 : 100 ≤ 100 * S := Nat.le_mul_of_pos_right 100 hS_pos
    have hsum : (K3 + K6 + 100) * S = K3 * S + K6 * S + 100 * S := by ring
    wr_omega
  have hPstep : P * (K3 * S + K6 * (M * bkNodeWords tw W + 1) + 100) ≤ (K3 + K6 + 100) * (P * S) := by
    calc P * _ ≤ P * ((K3 + K6 + 100) * S) := Nat.mul_le_mul_left P hstep_le
      _ = (K3 + K6 + 100) * (P * S) := by ring
  have h180 : 180 ≤ 200 * (P * S) := by have : 1 ≤ P * S := Nat.mul_pos hP_pos hS_pos; wr_omega
  have htot : (K1 + 2 * K2 + K3 + K6 + 300) * (P * S) =
      K1 * (P * S) + 2 * K2 * (P * S) + (K3 + K6 + 100) * (P * S) + 200 * (P * S) := by ring
  wr_omega

private theorem bkEval_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f enumSizeP : ℕ},
      prog.procs[f]? = some (bkEval enumSizeP) →
      Meets ws prog enumSizeP ((bkEnumSizeSpec ws).withCost fun ⟨tw, W, _, _, B, _, _, _, _, qs1, _, qs2, _, _, _⟩ _ =>
        K * bkEnumSizeCost tw W B.card qs1.length qs2.length) →
      Meets ws prog f ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
        K' * bkEvalCost tw W B.card qs1.length qs2.length) := by
  refine ⟨K + 160, fun hp hK => ?_⟩
  have hm := bkEval_meets (Tes := fun tw W b l1 l2 => K * bkEnumSizeCost tw W b l1 l2) hp hK
  refine hm.withCost_mono fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ => ?_
  dsimp only [bkEvalCost]
  wr_set M1 := bkMaxNodes W + 1
  wr_set EC := bkEnumSizeCost tw W B.card qs1.length qs2.length
  have hEC_pos : 1 ≤ EC := by
    dsimp only [EC, bkEnumSizeCost, bkEnumStepCost]
    exact Nat.mul_pos (Nat.pow_pos (by positivity)) (by wr_omega)
  have hM1_pos : 1 ≤ M1 := by wr_omega
  have h80e : 80 ≤ 80 * EC := Nat.le_mul_of_pos_right 80 hEC_pos
  have h1 : M1 * (K * EC + 80) ≤ (K + 80) * (M1 * EC) := by
    have : (K + 80) * (M1 * EC) = M1 * (K * EC + 80 * EC) := by ring
    have := Nat.mul_le_mul_left M1 (show K * EC + 80 ≤ K * EC + 80 * EC by wr_omega)
    wr_omega
  have h80 : 80 ≤ 80 * (M1 * EC) := Nat.le_mul_of_pos_right 80 (Nat.mul_pos hM1_pos hEC_pos)
  have htot : (K + 160) * (M1 * EC) = (K + 80) * (M1 * EC) + 80 * (M1 * EC) := by ring
  wr_omega

/-- Uniform-constant verification of `bkTransMod`. -/
theorem bkTransMod_meets_unif :
    ∃ Kbk : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      bkProjectMod.Placed prog idx → bkSetMod.Placed prog idx →
      bkTransMod.Placed prog idx →
      Meets ws prog (idx "bkEval") ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
        Kbk * bkEvalCost tw W B.card qs1.length qs2.length) := by
  obtain ⟨Kodo, _, _, _, htyp⟩ := typSeqMod_meets_unif
  obtain ⟨_, Kedges, _, _, hcore⟩ := bkCoreMod_meets_unif
  obtain ⟨_, _, _, Kjoin, Kval, hchk⟩ := bkChecksMod_meets_unif
  obtain ⟨Kpr, hprM⟩ := bkProjectMod_meets_unif
  obtain ⟨_, KhasLe, Kins, _, Kob, Ksob, Kls, hset⟩ := bkSetMod_meets_unif
  obtain ⟨Kvw, hKvw⟩ := bkCheckValidWrap_unif Kval
  obtain ⟨Kjw, hKjw⟩ := bkJoinSameWrap_unif Kjoin
  obtain ⟨Kczs, hKczs⟩ := bkCheckZStep_unif Kvw Kjw Kpr KhasLe
  obtain ⟨Kcz, hKcz⟩ := bkCheckZ_unif 21 kUnifFill Ksob Kls Kczs Kodo
  obtain ⟨Kcyzs, hKcyzs⟩ := bkCheckYZStep_unif Kvw Kpr KhasLe Kcz
  obtain ⟨Kcyz, hKcyz⟩ := bkCheckYZ_unif 21 kUnifFill Ksob Kls Kcyzs Kodo
  obtain ⟨Kcc, hKcc⟩ := bkCheckCand_unif Kvw Kedges Kpr KhasLe Kcyz
  obtain ⟨Kest, hKest⟩ := bkEnumStep_unif Kcc Kpr Kins
  obtain ⟨Kes, hKes⟩ := bkEnumSize_unif kUnifFill Kob Kest Kodo
  obtain ⟨Kbk, hKbk⟩ := bkEval_unif Kes
  refine ⟨Kbk, fun {ws prog idx} ha ht hc hk hprP hs hp => ?_⟩
  have ⟨hodo, _, _, _⟩ := htyp (w := ws) ha ht
  have ⟨_, hedgesCov, _, _⟩ := hcore (ws := ws) ha hc
  have ⟨_, _, _, hjoin, hvalid⟩ := hchk (ws := ws) ha ht hc hk
  have hpr := hprM (ws := ws) ha ht hc hprP
  have ⟨_, hhasLe, hinsert, _, hob, hsob, hls⟩ := hset (ws := ws) ha ht hc hk hs
  have hfill := fill_meets_unif (ws := ws) ha
  have hcs := copySlice_meets_unif (w := ws) ha
  have hvw := hKvw (hp "bkCheckValidWrap" (fun i => bkCheckValidWrap (i "bkCheckValid"))
    (List.Mem.head _)) hvalid
  have hjw := hKjw (hp "bkJoinSameWrap" (fun i => bkJoinSameWrap (i "bkJoinSame"))
    (List.Mem.tail _ (List.Mem.head _))) hjoin
  have hczs := hKczs (hp "bkCheckZStep" (fun i => bkCheckZStep (i "bkCheckValidWrap")
    (i "bkJoinSameWrap") (i "bkProject") (i "bkSetHasLe"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hvw hjw hpr hhasLe
  have hcz := hKcz (hp "bkCheckZ" (fun i => bkCheckZ (i "copySlice") (i "fill")
    (i "bkFillSeqOdoBounds") (i "bkLoadSeqs") (i "bkCheckZStep") (i "odoNext"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    hcs hfill hsob hls hczs hodo
  have hcyzs := hKcyzs (hp "bkCheckYZStep" (fun i => bkCheckYZStep (i "bkCheckValidWrap")
    (i "bkProject") (i "bkSetHasLe") (i "bkCheckZ"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    hvw hpr hhasLe hcz
  have hcyz := hKcyz (hp "bkCheckYZ" (fun i => bkCheckYZ (i "copySlice") (i "fill")
    (i "bkFillSeqOdoBounds") (i "bkLoadSeqs") (i "bkCheckYZStep") (i "odoNext"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))))) hcs hfill hsob hls hcyzs hodo
  have hcc := hKcc (hp "bkCheckCand" (fun i => bkCheckCand (i "bkCheckValidWrap") (i "bkEdgesCov")
    (i "bkProject") (i "bkSetHasLe") (i "bkCheckYZ"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _)))))))) hvw hedgesCov hpr hhasLe hcyz
  have hest := hKest (hp "bkEnumStep" (fun i => bkEnumStep (i "bkCheckCand") (i "bkProject")
    (i "bkSetInsert"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) hcc hpr hinsert
  have hes := hKes (hp "bkEnumSize" (fun i => bkEnumSize (i "fill") (i "bkFillOdoBounds")
    (i "bkEnumStep") (i "odoNext"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
    hfill hob hest hodo
  exact hKbk (hp "bkEval" (fun i => bkEval (i "bkEnumSize"))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))))))))) hes

end MinorDecomp.Dyn
