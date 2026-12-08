module

public import MinorDecomp.Dyn.WramBKProjBuild
public import MinorDecomp.Dyn.WramBKSet
public import MinorDecomp.Dyn.WramDynOpsUnifBk1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Uniform-Constant Verification of BK Projection and State-Set Modules (`WramDynOpsUnifBk2`)

Lifts `bkProjectMod` and `bkSetMod` to uniform-constant `Meets` statements (constants quantified
before word size, program, and placement), using the underlying `*_meets` theorems directly.
-/

public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `bkProjectMod` -/

private theorem bkProjMarkTerms_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f isTermP : ℕ},
      prog.procs[f]? = some (bkProjMarkTerms isTermP) →
      Meets ws prog isTermP ((bkProjIsTermSpec ws).withCost fun x _ => K * (x.2.2.2.1 + 1)) →
      Meets ws prog f ((bkProjMarkTermsSpec ws).withCost fun (buf, _, _, W) _ =>
        K' * (buf.getD 0 0 * (W + 1) + 1)) := by
  refine ⟨K + 65, fun hp hK => ?_⟩
  refine (bkProjMarkTerms_meets (Tit := fun W => K * (W + 1)) hp hK).withCost_mono
    fun (buf, _, _, W) _ => ?_
  dsimp only
  wr_set m := buf.getD 0 0
  have h1 : m * (K * (W + 1) + 30) = K * (m * (W + 1)) + 30 * m := by ring
  have h2 : m ≤ m * (W + 1) := Nat.le_mul_of_pos_right m (by wr_omega)
  have h3 : (K + 65) * (m * (W + 1) + 1) = K * (m * (W + 1)) + K + 65 * (m * (W + 1)) + 65 := by
    ring
  wr_omega

private theorem bkProjTrunkRoot_unif (K1 K2 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f isCAncP ancCntP : ℕ},
      prog.procs[f]? = some (bkProjTrunkRoot isCAncP ancCntP) →
      Meets ws prog isCAncP ((bkProjIsCommonAncSpec ws).withCost fun x _ => K1 * (x.2.2.1 + 1)) →
      Meets ws prog ancCntP ((bkProjAncCountSpec ws).withCost fun x _ => K2 * (x.2.1 + 1)) →
      Meets ws prog f ((bkProjTrunkRootSpec ws).withCost fun (_, _, m) _ => K * (m * m + 1)) := by
  refine ⟨2 * K1 + 2 * K2 + 85, fun hp hK1 hK2 => ?_⟩
  refine (bkProjTrunkRoot_meets (Tca := fun m => K1 * (m + 1)) (Tcnt := fun m => K2 * (m + 1))
    hp hK1 hK2).withCost_mono fun (_, _, m) _ => ?_
  dsimp only
  have hm1 : m * (m + 1) ≤ 2 * (m * m + 1) := by wr_nlinarith
  have hm : m ≤ m * m + 1 := by wr_nlinarith
  have h1 : K1 * (m * (m + 1)) ≤ 2 * K1 * (m * m + 1) := by
    calc K1 * (m * (m + 1)) ≤ K1 * (2 * (m * m + 1)) := Nat.mul_le_mul_left K1 hm1
      _ = 2 * K1 * (m * m + 1) := by ring
  have h2 : K2 * (m * (m + 1)) ≤ 2 * K2 * (m * m + 1) := by
    calc K2 * (m * (m + 1)) ≤ K2 * (2 * (m * m + 1)) := Nat.mul_le_mul_left K2 hm1
      _ = 2 * K2 * (m * m + 1) := by ring
  have hrew : m * (K1 * (m + 1) + K2 * (m + 1) + 42) + 40 =
      K1 * (m * (m + 1)) + K2 * (m * (m + 1)) + 42 * m + 40 := by ring
  have hsum : (2 * K1 + 2 * K2 + 85) * (m * m + 1) =
      2 * K1 * (m * m + 1) + 2 * K2 * (m * m + 1) + 85 * (m * m + 1) := by ring
  wr_omega

private theorem bkProjMarkTrunk_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f isTrunkP : ℕ},
      prog.procs[f]? = some (bkProjMarkTrunk isTrunkP) →
      Meets ws prog isTrunkP ((bkProjIsTrunkSpec ws).withCost fun x _ => K * (x.2.2.1 + 1)) →
      Meets ws prog f ((bkProjMarkTrunkSpec ws).withCost fun (_, _, m, _) _ => K' * (m * m + 1)) := by
  refine ⟨2 * K + 60, fun hp hK => ?_⟩
  refine (bkProjMarkTrunk_meets (Tit := fun m => K * (m + 1)) hp hK).withCost_mono
    fun (_, _, m, _) _ => ?_
  dsimp only
  have hm1 : m * (m + 1) ≤ 2 * (m * m + 1) := by wr_nlinarith
  have hm : m ≤ m * m + 1 := by wr_nlinarith
  have h1 : K * (m * (m + 1)) ≤ 2 * K * (m * m + 1) := by
    calc K * (m * (m + 1)) ≤ K * (2 * (m * m + 1)) := Nat.mul_le_mul_left K hm1
      _ = 2 * K * (m * m + 1) := by ring
  have hrew : m * (K * (m + 1) + 30) + 30 = K * (m * (m + 1)) + 30 * m + 30 := by ring
  have hsum : (2 * K + 60) * (m * m + 1) = 2 * K * (m * m + 1) + 60 * (m * m + 1) := by ring
  wr_omega

private theorem bkProjMarkCrit_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f trunkDegP : ℕ},
      prog.procs[f]? = some (bkProjMarkCrit trunkDegP) →
      Meets ws prog trunkDegP ((bkProjTrunkDegSpec ws).withCost fun x _ => K * (x.1.getD 0 0 + 1)) →
      Meets ws prog f ((bkProjMarkCritSpec ws).withCost fun (buf, _, _, _, _) _ =>
        K' * (buf.getD 0 0 * buf.getD 0 0 + 1)) := by
  refine ⟨2 * K + 95, fun hp hK => ?_⟩
  refine (bkProjMarkCrit_meets (Tdeg := fun m => K * (m + 1)) hp hK).withCost_mono
    fun (buf, _, _, _, _) _ => ?_
  dsimp only
  wr_set m := buf.getD 0 0
  have hm1 : m * (m + 1) ≤ 2 * (m * m + 1) := by wr_nlinarith
  have hm : m ≤ m * m + 1 := by wr_nlinarith
  have h1 : K * (m * (m + 1)) ≤ 2 * K * (m * m + 1) := by
    calc K * (m * (m + 1)) ≤ K * (2 * (m * m + 1)) := Nat.mul_le_mul_left K hm1
      _ = 2 * K * (m * m + 1) := by ring
  have hrew : m * (K * (m + 1) + 52) + 40 = K * (m * (m + 1)) + 52 * m + 40 := by ring
  have hsum : (2 * K + 95) * (m * m + 1) = 2 * K * (m * m + 1) + 95 * (m * m + 1) := by ring
  wr_omega

private theorem bkProjMarkHeads_unif (K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f alphaSubEqP : ℕ},
      prog.procs[f]? = some (bkProjMarkHeads alphaSubEqP) →
      Meets ws prog alphaSubEqP ((bkProjAlphaSubEqSpec ws).withCost fun x _ => K * (x.2.2.2.1 + 1)) →
      Meets ws prog f ((bkProjMarkHeadsSpec ws).withCost fun (buf, _, _, _, _, W) _ =>
        K' * (buf.getD 0 0 * (W + 1) + 1)) := by
  refine ⟨K + 120, fun hp hK => ?_⟩
  refine (bkProjMarkHeads_meets (Teq := fun W => K * (W + 1)) hp hK).withCost_mono
    fun (buf, _, _, _, _, W) _ => ?_
  dsimp only
  wr_set m := buf.getD 0 0
  have h1 : m * (K * (W + 1) + 75) + 45 = K * (m * (W + 1)) + 75 * m + 45 := by ring
  have h2 : m ≤ m * (W + 1) := Nat.le_mul_of_pos_right m (by wr_omega)
  have h3 : (K + 120) * (m * (W + 1) + 1) = K * (m * (W + 1)) + K + 120 * (m * (W + 1)) + 120 := by
    ring
  wr_omega

private theorem bkProjBuildRaw_unif (K1 K2 K3 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f nextInSegP nodeDeltaP appendShiftedP : ℕ},
      prog.procs[f]? = some (bkProjBuildRaw nextInSegP nodeDeltaP appendShiftedP) →
      Meets ws prog nextInSegP ((bkProjNextInSegSpec ws).withCost fun x _ => K1 * (x.1.getD 0 0 + 1)) →
      Meets ws prog nodeDeltaP ((bkProjNodeDeltaSpec ws).withCost fun x _ => K2 * (x.2.2.2.1 + 1)) →
      Meets ws prog appendShiftedP ((bkProjAppendShiftedSpec ws).withCost fun x _ =>
        K3 * (x.1.getD (1 + x.2.2.2.1 * bkNodeWords x.2.1 x.2.2.1 + x.2.2.1 + 2) 0 + 1)) →
      Meets ws prog f ((bkProjBuildRawSpec ws).withCost fun (buf, _, _, _, tw, W, _, _) _ =>
        let m := buf.getD 0 0
        K * (m * (m + W + tw + 1) + 1)) := by
  refine ⟨K1 + K2 + 4 * K3 + 90, fun hp hK1 hK2 hK3 => ?_⟩
  have hm := bkProjBuildRaw_meets
    (Tnx := fun m => K1 * (m + 1)) (Tdel := fun W => K2 * (W + 1)) (Tapp := fun l => K3 * (l + 1))
    hp hK1 hK2 hK3 (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun (buf, _, _, _, tw, W, _, _) _ => ?_
  dsimp only
  wr_set m := buf.getD 0 0
  wr_set S := m + W + tw + 1
  have h1 : K1 * (m + 1) ≤ K1 * S := Nat.mul_le_mul_left K1 (by wr_omega)
  have h2 : K2 * (W + 1) ≤ K2 * S := Nat.mul_le_mul_left K2 (by wr_omega)
  have h3 : K3 * (2 * tw + 3 + 1) ≤ 4 * K3 * S := by
    calc K3 * (2 * tw + 3 + 1) ≤ K3 * (4 * S) := Nat.mul_le_mul_left K3 (by dsimp only [S]; wr_omega)
      _ = 4 * K3 * S := by ring
  have h4 : m * (K2 * (W + 1) + K3 * (2 * tw + 3 + 1) + K1 * (m + 1) + 42) ≤
      m * ((K1 + K2 + 4 * K3 + 42) * S) := by
    refine Nat.mul_le_mul_left m ?_
    have : (K1 + K2 + 4 * K3 + 42) * S = K1 * S + K2 * S + 4 * K3 * S + 42 * S := by ring
    have : 42 ≤ 42 * S := Nat.le_mul_of_pos_right 42 (by wr_omega)
    wr_omega
  have h5 : m * ((K1 + K2 + 4 * K3 + 42) * S) = (K1 + K2 + 4 * K3 + 42) * (m * S) := by ring
  have h6 : (K1 + K2 + 4 * K3 + 90) * (m * S + 1) =
      (K1 + K2 + 4 * K3 + 42) * (m * S) + 48 * (m * S) + (K1 + K2 + 4 * K3 + 90) := by ring
  wr_omega

private theorem bkProjWriteNode_unif (K1 K2 K3 K4 K5 K6 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program}
      {f fillP nodeParP writeAlphaP buildRawP typSeqP copySliceP : ℕ},
      prog.procs[f]? = some (bkProjWriteNode fillP nodeParP writeAlphaP buildRawP typSeqP copySliceP) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)) →
      Meets ws prog nodeParP ((bkProjNodeParSpec ws).withCost fun x _ => K2 * (x.1.getD 0 0 + 1)) →
      Meets ws prog writeAlphaP ((bkProjWriteAlphaSpec ws).withCost fun x _ => K3 * (x.2.2.2.1 + 1)) →
      Meets ws prog buildRawP ((bkProjBuildRawSpec ws).withCost fun x _ =>
        let m := x.1.getD 0 0; K4 * (m * (m + x.2.2.2.2.2.1 + x.2.2.2.2.1 + 1) + 1)) →
      Meets ws prog typSeqP ((typSeqSpec ws).withCost fun x _ =>
        K5 * ((x.1.length + 1) * (x.1.length + 1))) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K6 * (x.2.2.2.2 + 1)) →
      Meets ws prog f ((bkProjWriteNodeSpec ws).withCost fun (buf, _, _, _, _, _, tw, W, _, _) _ =>
        let m := buf.getD 0 0
        let R := bkMaxNodes W * (2 * tw + 3)
        K * (m * (m + W + tw + 1) + (R + 1) * (R + 1))) := by
  refine ⟨K1 + K2 + K3 + K4 + K5 + K6 + 180, fun hp hK1 hK2 hK3 hK4 hK5 hK6 => ?_⟩
  have hm := bkProjWriteNode_meets
    (Tfill := fun n => K1 * (n + 1)) (Tnp := fun m => K2 * (m + 1))
    (Twa := fun W => K3 * (W + 1)) (Tbr := fun m tw W => K4 * (m * (m + W + tw + 1) + 1))
    (Ttyp := fun n => K5 * ((n + 1) * (n + 1))) (Tcopy := fun n => K6 * (n + 1))
    hp hK1 hK2 hK3 hK4 hK5 hK6
    (fun _ _ h => Nat.mul_le_mul_left _ (Nat.mul_le_mul (by wr_omega) (by wr_omega)))
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun (buf, _, _, _, _, _, tw, W, _, _) _ => ?_
  dsimp only
  wr_set m := buf.getD 0 0
  wr_set R := bkMaxNodes W * (2 * tw + 3)
  wr_set A := m * (m + W + tw + 1)
  wr_set B := (R + 1) * (R + 1)
  have hM_pos : 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_omega
  have hW_le_M : W + 1 ≤ bkMaxNodes W := by
    unfold bkMaxNodes
    have : W + 1 ≤ (W + 1) * (W + 1) := Nat.le_mul_self (W + 1)
    wr_nlinarith
  have hW_le_R : W + 1 ≤ R := by
    have : bkMaxNodes W * 1 ≤ bkMaxNodes W * (2 * tw + 3) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [R]; wr_omega
  have htw_le_R : 2 * tw + 3 ≤ R := by
    have : 1 * (2 * tw + 3) ≤ bkMaxNodes W * (2 * tw + 3) := Nat.mul_le_mul_right _ hM_pos
    dsimp only [R]; wr_omega
  have h1_le_B : 1 ≤ B := by dsimp only [B]; wr_nlinarith
  have hR_le_B : R + 1 ≤ B := by dsimp only [B]; exact Nat.le_mul_self (R + 1)
  have hm_le_AB : m + 1 ≤ A + B := by
    have : m ≤ A := by dsimp only [A]; exact Nat.le_mul_of_pos_right m (by wr_omega)
    wr_omega
  have h1 : K1 * (2 * tw + 3 + 1) ≤ K1 * (A + B) := Nat.mul_le_mul_left K1 (by wr_omega)
  have h2 : K2 * (m + 1) ≤ K2 * (A + B) := Nat.mul_le_mul_left K2 hm_le_AB
  have h3 : K3 * (W + 1) ≤ K3 * (A + B) := Nat.mul_le_mul_left K3 (by wr_omega)
  have h4 : K4 * (A + 1) ≤ K4 * (A + B) := Nat.mul_le_mul_left K4 (by wr_omega)
  have h5 : K5 * B ≤ K5 * (A + B) := Nat.mul_le_mul_left K5 (by wr_omega)
  have h6 : K6 * (2 * tw + 3 + 1) ≤ K6 * (A + B) := Nat.mul_le_mul_left K6 (by wr_omega)
  have h7 : 180 ≤ 180 * (A + B) := Nat.le_mul_of_pos_right 180 (by wr_omega)
  have hsum : (K1 + K2 + K3 + K4 + K5 + K6 + 180) * (A + B) =
      K1 * (A + B) + K2 * (A + B) + K3 * (A + B) + K4 * (A + B) + K5 * (A + B) + K6 * (A + B) +
        180 * (A + B) := by ring
  wr_omega

private theorem bkProjMarkAll_unif (K1 K2 K3 K4 K5 K6 K7 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program}
      {f ancMatP markTermsP trunkRootP markTrunkP markCritP markHeadsP orderHeadsP : ℕ},
      prog.procs[f]? = some (bkProjMarkAll ancMatP markTermsP trunkRootP markTrunkP markCritP markHeadsP orderHeadsP) →
      Meets ws prog ancMatP ((bkAncMatSpec ws).withCost fun x _ =>
        K1 * (x.1.getD 0 0 * x.1.getD 0 0 + 1)) →
      Meets ws prog markTermsP ((bkProjMarkTermsSpec ws).withCost fun x _ =>
        K2 * (x.1.getD 0 0 * (x.2.2.2 + 1) + 1)) →
      Meets ws prog trunkRootP ((bkProjTrunkRootSpec ws).withCost fun x _ =>
        K3 * (x.2.2 * x.2.2 + 1)) →
      Meets ws prog markTrunkP ((bkProjMarkTrunkSpec ws).withCost fun x _ =>
        K4 * (x.2.2.1 * x.2.2.1 + 1)) →
      Meets ws prog markCritP ((bkProjMarkCritSpec ws).withCost fun x _ =>
        K5 * (x.1.getD 0 0 * x.1.getD 0 0 + 1)) →
      Meets ws prog markHeadsP ((bkProjMarkHeadsSpec ws).withCost fun x _ =>
        K6 * (x.1.getD 0 0 * (x.2.2.2.2.2 + 1) + 1)) →
      Meets ws prog orderHeadsP ((bkProjOrderHeadsSpec ws).withCost fun x _ =>
        K7 * (x.2.1 + 1)) →
      Meets ws prog f ((bkProjMarkAllSpec ws).withCost fun ⟨_, W, q, _, _⟩ _ =>
        let m := q.1.1; K * (m * (m + W + 1) + 1)) := by
  refine ⟨K1 + K2 + K3 + K4 + K5 + K6 + K7 + 120, fun hp hK1 hK2 hK3 hK4 hK5 hK6 hK7 => ?_⟩
  have hm := bkProjMarkAll_meets
    (Tanc := fun m => K1 * (m * m + 1)) (Tmte := fun m W => K2 * (m * (W + 1) + 1))
    (Ttr := fun m => K3 * (m * m + 1)) (Tmt := fun m => K4 * (m * m + 1))
    (Tmc := fun m => K5 * (m * m + 1)) (Tmh := fun m W => K6 * (m * (W + 1) + 1))
    (Tord := fun m => K7 * (m + 1))
    hp hK1 hK2 hK3 hK4 hK5 hK6 hK7
  refine hm.withCost_mono fun ⟨_, W, q, _, _⟩ _ => ?_
  dsimp only
  wr_set m := q.1.1
  wr_set S := m * (m + W + 1) + 1
  have h1 : m * m + 1 ≤ S := by
    have : m * m ≤ m * (m + W + 1) := Nat.mul_le_mul_left m (by wr_omega)
    dsimp only [S]; wr_omega
  have h2 : m * (W + 1) + 1 ≤ S := by
    have : m * (W + 1) ≤ m * (m + W + 1) := Nat.mul_le_mul_left m (by wr_omega)
    dsimp only [S]; wr_omega
  have h3 : m + 1 ≤ S := by
    have : m ≤ m * (m + W + 1) := Nat.le_mul_of_pos_right m (by wr_omega)
    dsimp only [S]; wr_omega
  have hc1 := Nat.mul_le_mul_left K1 h1
  have hc2 := Nat.mul_le_mul_left K2 h2
  have hc3 := Nat.mul_le_mul_left K3 h1
  have hc4 := Nat.mul_le_mul_left K4 h1
  have hc5 := Nat.mul_le_mul_left K5 h1
  have hc6 := Nat.mul_le_mul_left K6 h2
  have hc7 := Nat.mul_le_mul_left K7 h3
  have hc8 : 120 ≤ 120 * S := Nat.le_mul_of_pos_right 120 (by dsimp only [S]; wr_omega)
  have hsum : (K1 + K2 + K3 + K4 + K5 + K6 + K7 + 120) * S =
      K1 * S + K2 * S + K3 * S + K4 * S + K5 * S + K6 * S + K7 * S + 120 * S := by ring
  wr_omega

private theorem bkProjWriteNodes_unif (K1 K2 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f fillP writeNodeP : ℕ},
      prog.procs[f]? = some (bkProjWriteNodes fillP writeNodeP) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)) →
      Meets ws prog writeNodeP ((bkProjWriteNodeSpec ws).withCost fun x _ =>
        let m := x.1.getD 0 0
        let R := bkMaxNodes x.2.2.2.2.2.2.2.1 * (2 * x.2.2.2.2.2.2.1 + 3)
        K2 * (m * (m + x.2.2.2.2.2.2.2.1 + x.2.2.2.2.2.2.1 + 1) + (R + 1) * (R + 1))) →
      Meets ws prog f ((bkProjWriteNodesSpec ws).withCost fun ⟨tw, W, _, _, _, _, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); K * (M * (R + 1) * (R + 1))) := by
  refine ⟨2 * K1 + 3 * K2 + 140, fun hp hK1 hK2 => ?_⟩
  have hm := bkProjWriteNodes_meets
    (Tfill := fun n => K1 * (n + 1))
    (Twn := fun m tw W =>
      let R := bkMaxNodes W * (2 * tw + 3)
      K2 * (m * (m + W + tw + 1) + (R + 1) * (R + 1)))
    hp hK1 hK2 (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, q, _, _, _, _, _, _, _⟩ _ => ?_
  dsimp only
  wr_set m := q.1.1
  wr_set M := bkMaxNodes W
  wr_set R := M * (2 * tw + 3)
  wr_set C := M * (R + 1) * (R + 1)
  have hmM : m ≤ M := Nat.lt_succ_iff.mp q.1.2
  have hM_pos : 1 ≤ M := by dsimp only [M]; unfold bkMaxNodes; wr_omega
  have hW_le_M : W + 1 ≤ M := by
    dsimp only [M]; unfold bkMaxNodes
    have : W + 1 ≤ (W + 1) * (W + 1) := Nat.le_mul_self (W + 1); wr_nlinarith
  have hM_le_R : M ≤ R := by
    have : M * 1 ≤ M * (2 * tw + 3) := Nat.mul_le_mul_left M (by wr_omega)
    dsimp only [R]; wr_omega
  have htw_le_R : 2 * tw + 3 ≤ R := by
    have : 1 * (2 * tw + 3) ≤ M * (2 * tw + 3) := Nat.mul_le_mul_right _ hM_pos
    dsimp only [R]; wr_omega
  have h2M_le_R : 2 * M ≤ R := by
    have : M * 2 ≤ M * (2 * tw + 3) := Nat.mul_le_mul_left M (by wr_omega)
    dsimp only [R]; wr_omega
  have hR1_pos : 1 ≤ R + 1 := by wr_omega
  have hC_pos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos hM_pos hR1_pos) hR1_pos
  have hMR_le_C : M * (R + 1) ≤ C := Nat.le_mul_of_pos_right _ hR1_pos
  have h2_le_MR : 2 ≤ M * (R + 1) := le_trans (by wr_omega) (Nat.le_mul_of_pos_left _ hM_pos)
  have hm_sq : m * (m + W + tw + 1) ≤ 2 * ((R + 1) * (R + 1)) := by
    calc m * (m + W + tw + 1) ≤ (R + 1) * (2 * (R + 1)) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ = 2 * ((R + 1) * (R + 1)) := by ring
  have hst_le : bkStateWords tw W + 1 ≤ 2 * C := by
    unfold bkStateWords bkNodeWords
    change 1 + M * (W + 2 * tw + 6) + 1 ≤ 2 * C
    have hnw : W + 2 * tw + 6 ≤ 2 * (R + 1) := by wr_omega
    have h1 : M * (W + 2 * tw + 6) ≤ M * (2 * (R + 1)) := Nat.mul_le_mul_left M hnw
    have h2 : M * (2 * (R + 1)) = 2 * (M * (R + 1)) := by ring
    have h3C : 3 * (M * (R + 1)) ≤ C := by
      dsimp only [C]
      calc 3 * (M * (R + 1)) = M * (R + 1) * 3 := by ring
        _ ≤ M * (R + 1) * (R + 1) := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have h1 : K1 * (bkStateWords tw W + 1) ≤ 2 * K1 * C := by
    calc K1 * (bkStateWords tw W + 1) ≤ K1 * (2 * C) := Nat.mul_le_mul_left K1 hst_le
      _ = 2 * K1 * C := by ring
  have h2 : M * (K2 * (m * (m + W + tw + 1) + (R + 1) * (R + 1)) + 40) ≤ (3 * K2 + 40) * C := by
    have hA : m * (m + W + tw + 1) + (R + 1) * (R + 1) ≤ 3 * ((R + 1) * (R + 1)) := by wr_omega
    have hK2' : K2 * (m * (m + W + tw + 1) + (R + 1) * (R + 1)) ≤ 3 * K2 * ((R + 1) * (R + 1)) := by
      calc K2 * _ ≤ K2 * (3 * ((R + 1) * (R + 1))) := Nat.mul_le_mul_left K2 hA
        _ = 3 * K2 * ((R + 1) * (R + 1)) := by ring
    have hR2_pos : 1 ≤ (R + 1) * (R + 1) := Nat.mul_pos hR1_pos hR1_pos
    have h40 : 40 ≤ 40 * ((R + 1) * (R + 1)) := Nat.le_mul_of_pos_right 40 hR2_pos
    have hmul : M * (K2 * (m * (m + W + tw + 1) + (R + 1) * (R + 1)) + 40) ≤
        M * ((3 * K2 + 40) * ((R + 1) * (R + 1))) := by
      refine Nat.mul_le_mul_left M ?_
      have : (3 * K2 + 40) * ((R + 1) * (R + 1)) =
          3 * K2 * ((R + 1) * (R + 1)) + 40 * ((R + 1) * (R + 1)) := by ring
      wr_omega
    have heq : M * ((3 * K2 + 40) * ((R + 1) * (R + 1))) = (3 * K2 + 40) * C := by
      dsimp only [C]; ring
    wr_omega
  have h3 : 100 ≤ 100 * C := Nat.le_mul_of_pos_right 100 hC_pos
  have hsum : (2 * K1 + 3 * K2 + 140) * C = 2 * K1 * C + (3 * K2 + 40) * C + 100 * C := by ring
  wr_omega

private theorem bkProject_unif (K1 K2 K3 K4 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f fillP subCardP markAllP writeNodesP : ℕ},
      prog.procs[f]? = some (bkProject fillP subCardP markAllP writeNodesP) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)) →
      Meets ws prog subCardP ((bkProjSubCardSpec ws).withCost fun x _ => K2 * (x.2 + 1)) →
      Meets ws prog markAllP ((bkProjMarkAllSpec ws).withCost fun x _ =>
        let m := x.2.2.1.1.1; K3 * (m * (m + x.2.1 + 1) + 1)) →
      Meets ws prog writeNodesP ((bkProjWriteNodesSpec ws).withCost fun x _ =>
        let M := bkMaxNodes x.2.1; let R := M * (2 * x.1 + 3); K4 * (M * (R + 1) * (R + 1))) →
      Meets ws prog f ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); K * (M * (R + 1) * (R + 1))) := by
  refine ⟨2 * K1 + K2 + 2 * K3 + K4 + 160, fun hp hK1 hK2 hK3 hK4 => ?_⟩
  have hm := bkProject_meets
    (Tfill := fun n => K1 * (n + 1)) (Tsc := fun W => K2 * (W + 1))
    (Tma := fun m W => K3 * (m * (m + W + 1) + 1))
    (Twn := fun tw W => let M := bkMaxNodes W; let R := M * (2 * tw + 3); K4 * (M * (R + 1) * (R + 1)))
    hp hK1 hK2 hK3 hK4
    (fun m1 m2 W h => Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul h (show m1 + W + 1 ≤ m2 + W + 1 by wr_omega); wr_omega))
  refine hm.withCost_mono fun ⟨tw, W, _, _, _, _⟩ _ => ?_
  dsimp only
  wr_set M := bkMaxNodes W
  wr_set R := M * (2 * tw + 3)
  wr_set C := M * (R + 1) * (R + 1)
  have hM_pos : 1 ≤ M := by dsimp only [M]; unfold bkMaxNodes; wr_omega
  have hW_le_M : W + 1 ≤ M := by
    dsimp only [M]; unfold bkMaxNodes
    have : W + 1 ≤ (W + 1) * (W + 1) := Nat.le_mul_self (W + 1); wr_nlinarith
  have hM_le_R : M ≤ R := by
    have : M * 1 ≤ M * (2 * tw + 3) := Nat.mul_le_mul_left M (by wr_omega)
    dsimp only [R]; wr_omega
  have htw_le_R : 2 * tw + 3 ≤ R := by
    have : 1 * (2 * tw + 3) ≤ M * (2 * tw + 3) := Nat.mul_le_mul_right _ hM_pos
    dsimp only [R]; wr_omega
  have hR1_pos : 1 ≤ R + 1 := by wr_omega
  have hC_pos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos hM_pos hR1_pos) hR1_pos
  have hMR_le_C : M * (R + 1) ≤ C := Nat.le_mul_of_pos_right _ hR1_pos
  have h2_le_MR : 2 ≤ M * (R + 1) := le_trans (by wr_omega) (Nat.le_mul_of_pos_left _ hM_pos)
  have h3C : 3 * (M * (R + 1)) ≤ C := by
    dsimp only [C]
    calc 3 * (M * (R + 1)) = M * (R + 1) * 3 := by ring
      _ ≤ M * (R + 1) * (R + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have h1 : K1 * (bkStateWords tw W + 1) ≤ 2 * K1 * C := by
    have hnw : W + 2 * tw + 6 ≤ 2 * (R + 1) := by wr_omega
    have hst : bkStateWords tw W + 1 ≤ 2 * C := by
      unfold bkStateWords bkNodeWords
      change 1 + M * (W + 2 * tw + 6) + 1 ≤ 2 * C
      have h1' : M * (W + 2 * tw + 6) ≤ M * (2 * (R + 1)) := Nat.mul_le_mul_left M hnw
      have h2' : M * (2 * (R + 1)) = 2 * (M * (R + 1)) := by ring
      wr_omega
    calc K1 * (bkStateWords tw W + 1) ≤ K1 * (2 * C) := Nat.mul_le_mul_left K1 hst
      _ = 2 * K1 * C := by ring
  have h2 : K2 * (W + 1) ≤ K2 * C := by
    have : M ≤ M * (R + 1) := Nat.le_mul_of_pos_right M hR1_pos
    exact Nat.mul_le_mul_left K2 (by wr_omega)
  have h3 : K3 * (M * (M + W + 1) + 1) ≤ 2 * K3 * C := by
    have hMW : M + W + 1 ≤ R + 1 := by
      have : 2 * M ≤ R := by
        have : M * 2 ≤ M * (2 * tw + 3) := Nat.mul_le_mul_left M (by wr_omega)
        dsimp only [R]; wr_omega
      wr_omega
    have hle : M * (M + W + 1) + 1 ≤ 2 * C := by
      have h1' : M * (M + W + 1) ≤ M * (R + 1) := Nat.mul_le_mul_left M hMW
      wr_omega
    calc K3 * (M * (M + W + 1) + 1) ≤ K3 * (2 * C) := Nat.mul_le_mul_left K3 hle
      _ = 2 * K3 * C := by ring
  have h4 : 160 ≤ 160 * C := Nat.le_mul_of_pos_right 160 hC_pos
  have hsum : (2 * K1 + K2 + 2 * K3 + K4 + 160) * C =
      2 * K1 * C + K2 * C + 2 * K3 * C + K4 * C + 160 * C := by ring
  wr_omega

/-- Uniform-constant verification of `bkProjectMod`. -/
theorem bkProjectMod_meets_unif :
    ∃ Kpr : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkProjectMod.Placed prog idx →
      Meets ws prog (idx "bkProject") ((bkProjectSpec ws).withCost fun ⟨tw, W, _, _, _, _⟩ _ =>
        let M := bkMaxNodes W; let R := M * (2 * tw + 3); Kpr * (M * (R + 1) * (R + 1))) := by
  obtain ⟨_, _, Kts, _, htyp⟩ := typSeqMod_meets_unif
  obtain ⟨_, _, _, Kanc, hcore⟩ := bkCoreMod_meets_unif
  obtain ⟨Kmte, hKmte⟩ := bkProjMarkTerms_unif 135
  obtain ⟨Ktr, hKtr⟩ := bkProjTrunkRoot_unif 45 32
  obtain ⟨Kmt, hKmt⟩ := bkProjMarkTrunk_unif 45
  obtain ⟨Kmc, hKmc⟩ := bkProjMarkCrit_unif 55
  obtain ⟨Kmh, hKmh⟩ := bkProjMarkHeads_unif 100
  obtain ⟨Kbr, hKbr⟩ := bkProjBuildRaw_unif 62 95 45
  obtain ⟨Kwn, hKwn⟩ := bkProjWriteNode_unif kUnifFill (45 + 50) (2 * kUnifFill + 115) Kbr Kts 21
  obtain ⟨Kma, hKma⟩ := bkProjMarkAll_unif Kanc Kmte Ktr Kmt Kmc Kmh 50
  obtain ⟨Kwnodes, hKwnodes⟩ := bkProjWriteNodes_unif kUnifFill Kwn
  obtain ⟨Kpr, hKpr⟩ := bkProject_unif kUnifFill 60 Kma Kwnodes
  refine ⟨Kpr, fun {ws prog idx} ha ht hc hp => ?_⟩
  have ⟨_, _, hts, _⟩ := htyp (w := ws) ha ht
  have ⟨_, _, _, hanc⟩ := hcore (ws := ws) ha hc
  have hfill := fill_meets_unif (ws := ws) ha
  have hcs := copySlice_meets_unif (w := ws) ha
  have hsc : Meets ws prog (idx "bkProjSubCard")
      ((bkProjSubCardSpec ws).withCost fun (_, W) _ => 60 * (W + 1)) :=
    (bkProjSubCard_meets (hp "bkProjSubCard" (fun _ => bkProjSubCard) (by first | mem_step | simp [bkProjectMod]))).withCost_mono
      fun (_, W) _ => by dsimp only; wr_omega
  have hit : Meets ws prog (idx "bkProjIsTerm")
      ((bkProjIsTermSpec ws).withCost fun (_, _, _, W, _) _ => 135 * (W + 1)) :=
    (bkProjIsTerm_meets (hp "bkProjIsTerm" (fun _ => bkProjIsTerm) (by first | mem_step | simp [bkProjectMod]))).withCost_mono
      fun (_, _, _, W, _) _ => by dsimp only; wr_omega
  have hmte := hKmte (hp "bkProjMarkTerms" (fun i => bkProjMarkTerms (i "bkProjIsTerm"))
    (by first | mem_step | simp [bkProjectMod])) hit
  have hca : Meets ws prog (idx "bkProjIsCommonAnc")
      ((bkProjIsCommonAncSpec ws).withCost fun (_, _, m, _) _ => 45 * (m + 1)) :=
    (bkProjIsCommonAnc_meets (hp "bkProjIsCommonAnc" (fun _ => bkProjIsCommonAnc)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, _, m, _) _ => by dsimp only; wr_omega
  have hac : Meets ws prog (idx "bkProjAncCount")
      ((bkProjAncCountSpec ws).withCost fun (_, m, _) _ => 32 * (m + 1)) :=
    (bkProjAncCount_meets (hp "bkProjAncCount" (fun _ => bkProjAncCount)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, m, _) _ => by dsimp only; wr_omega
  have htr := hKtr (hp "bkProjTrunkRoot" (fun i => bkProjTrunkRoot (i "bkProjIsCommonAnc")
    (i "bkProjAncCount")) (by first | mem_step | simp [bkProjectMod])) hca hac
  have hist : Meets ws prog (idx "bkProjIsTrunk")
      ((bkProjIsTrunkSpec ws).withCost fun (_, _, m, _, _) _ => 45 * (m + 1)) :=
    (bkProjIsTrunk_meets (hp "bkProjIsTrunk" (fun _ => bkProjIsTrunk)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, _, m, _, _) _ => by dsimp only; wr_omega
  have hmt := hKmt (hp "bkProjMarkTrunk" (fun i => bkProjMarkTrunk (i "bkProjIsTrunk"))
    (by first | mem_step | simp [bkProjectMod])) hist
  have htd : Meets ws prog (idx "bkProjTrunkDeg")
      ((bkProjTrunkDegSpec ws).withCost fun (buf, _, _, _, _) _ => 55 * (buf.getD 0 0 + 1)) :=
    (bkProjTrunkDeg_meets (hp "bkProjTrunkDeg" (fun _ => bkProjTrunkDeg)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (buf, _, _, _, _) _ => by dsimp only; wr_omega
  have hmc := hKmc (hp "bkProjMarkCrit" (fun i => bkProjMarkCrit (i "bkProjTrunkDeg"))
    (by first | mem_step | simp [bkProjectMod])) htd
  have haeq : Meets ws prog (idx "bkProjAlphaSubEq")
      ((bkProjAlphaSubEqSpec ws).withCost fun (_, _, _, W, _, _) _ => 100 * (W + 1)) :=
    (bkProjAlphaSubEq_meets (hp "bkProjAlphaSubEq" (fun _ => bkProjAlphaSubEq)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, _, _, W, _, _) _ => by dsimp only; wr_omega
  have hmh := hKmh (hp "bkProjMarkHeads" (fun i => bkProjMarkHeads (i "bkProjAlphaSubEq"))
    (by first | mem_step | simp [bkProjectMod])) haeq
  have hord : Meets ws prog (idx "bkProjOrderHeads")
      ((bkProjOrderHeadsSpec ws).withCost fun (_, m, _) _ => 50 * (m + 1)) :=
    (bkProjOrderHeads_meets (hp "bkProjOrderHeads" (fun _ => bkProjOrderHeads)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, m, _) _ => by dsimp only; wr_omega
  have hsh : Meets ws prog (idx "bkProjSegHead")
      ((bkProjSegHeadSpec ws).withCost fun (_, _, _, _, fuel, _) _ => 45 * (fuel + 1)) :=
    (bkProjSegHead_meets (hp "bkProjSegHead" (fun _ => bkProjSegHead)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, _, _, _, fuel, _) _ => by dsimp only; wr_omega
  have hnx : Meets ws prog (idx "bkProjNextInSeg")
      ((bkProjNextInSegSpec ws).withCost fun (buf, _, _, _, _, _) _ => 62 * (buf.getD 0 0 + 1)) :=
    (bkProjNextInSeg_meets (hp "bkProjNextInSeg" (fun _ => bkProjNextInSeg)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (buf, _, _, _, _, _) _ => by dsimp only; wr_omega
  have hwa : Meets ws prog (idx "bkProjWriteAlpha")
      ((bkProjWriteAlphaSpec ws).withCost fun (_, _, _, W, _) _ =>
        (2 * kUnifFill + 115) * (W + 1)) :=
    (bkProjWriteAlpha_meets (Tfill := fun n => kUnifFill * (n + 1))
      (hp "bkProjWriteAlpha" (fun i => bkProjWriteAlpha (i "fill")) (by first | mem_step | simp [bkProjectMod]))
      hfill).withCost_mono fun (_, _, _, W, _) _ => by dsimp only; wr_nlinarith
  have hnd : Meets ws prog (idx "bkProjNodeDelta")
      ((bkProjNodeDeltaSpec ws).withCost fun (_, _, _, W, _, _) _ => 95 * (W + 1)) :=
    (bkProjNodeDelta_meets (hp "bkProjNodeDelta" (fun _ => bkProjNodeDelta)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (_, _, _, W, _, _) _ => by dsimp only; wr_omega
  have happ : Meets ws prog (idx "bkProjAppendShifted")
      ((bkProjAppendShiftedSpec ws).withCost fun (buf, tw, W, cur, _, _) _ =>
        45 * (buf.getD (1 + cur * bkNodeWords tw W + W + 2) 0 + 1)) :=
    (bkProjAppendShifted_meets (hp "bkProjAppendShifted" (fun _ => bkProjAppendShifted)
      (by first | mem_step | simp [bkProjectMod]))).withCost_mono fun (buf, tw, W, cur, _, _) _ => by dsimp only; wr_omega
  have hbr := hKbr (hp "bkProjBuildRaw" (fun i => bkProjBuildRaw (i "bkProjNextInSeg")
    (i "bkProjNodeDelta") (i "bkProjAppendShifted")) (by first | mem_step | simp [bkProjectMod])) hnx hnd happ
  have hnp : Meets ws prog (idx "bkProjNodePar")
      ((bkProjNodeParSpec ws).withCost fun (buf, _, _, _, _, _, _) _ =>
        (45 + 50) * (buf.getD 0 0 + 1)) :=
    (bkProjNodePar_meets (Tsh := fun m => 45 * (m + 1))
      (hp "bkProjNodePar" (fun i => bkProjNodePar (i "bkProjSegHead")) (by first | mem_step | simp [bkProjectMod]))
      hsh).withCost_mono fun (buf, _, _, _, _, _, _) _ => by dsimp only; wr_omega
  have hwn := hKwn (hp "bkProjWriteNode" (fun i => bkProjWriteNode (i "fill") (i "bkProjNodePar")
    (i "bkProjWriteAlpha") (i "bkProjBuildRaw") (i "typSeq") (i "copySlice"))
    (by first | mem_step | simp [bkProjectMod])) hfill hnp hwa hbr hts hcs
  have hma := hKma (hp "bkProjMarkAll" (fun i => bkProjMarkAll (i "bkAncMat") (i "bkProjMarkTerms")
    (i "bkProjTrunkRoot") (i "bkProjMarkTrunk") (i "bkProjMarkCrit") (i "bkProjMarkHeads")
    (i "bkProjOrderHeads")) (by first | mem_step | simp [bkProjectMod])) hanc hmte htr hmt hmc hmh hord
  have hwnodes := hKwnodes (hp "bkProjWriteNodes" (fun i => bkProjWriteNodes (i "fill")
    (i "bkProjWriteNode")) (by first | mem_step | simp [bkProjectMod])) hfill hwn
  exact hKpr (hp "bkProject" (fun i => bkProject (i "fill") (i "bkProjSubCard") (i "bkProjMarkAll")
    (i "bkProjWriteNodes")) (by first | mem_step | simp [bkProjectMod])) hfill hsc hma hwnodes

/-! ## Section 2: `bkSetMod` -/

private theorem bkSetRel_unif (mode K : ℕ) :
    ∃ K', ∀ {ws : ℕ} {prog : Program} {f relP : ℕ},
      prog.procs[f]? = some (bkSetRel relP) →
      Meets ws prog relP ((bkCharModeSpec ws mode).withCost fun (buf1, _, tw, W) _ =>
        let m := buf1.getD 0 0
        K * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) →
      Meets ws prog f ((bkSetRelSpec ws mode).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        K' * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) := by
  refine ⟨K + 164, fun hp hK => ?_⟩
  have hmono : ∀ m1 m2 tw W, m1 ≤ m2 →
      K * (m1 ^ m1 * (m1 * (W + (tw + 1) * (tw + 1) + 1) + 1) + m1 + 1) ≤
      K * (m2 ^ m2 * (m2 * (W + (tw + 1) * (tw + 1) + 1) + 1) + m2 + 1) := by
    intro m1 m2 tw W hle
    apply Nat.mul_le_mul_left
    have hpow : m1 ^ m1 ≤ m2 ^ m2 := by
      calc m1 ^ m1 ≤ m2 ^ m1 := Nat.pow_le_pow_left hle m1
        _ ≤ m2 ^ m2 := by
          rcases Nat.eq_zero_or_pos m2 with rfl | hm2pos
          · have : m1 = 0 := by wr_omega
            subst this; simp
          · exact Nat.pow_le_pow_right hm2pos hle
    have hlin : m1 * (W + (tw + 1) * (tw + 1) + 1) + 1 ≤ m2 * (W + (tw + 1) * (tw + 1) + 1) + 1 := by
      have := Nat.mul_le_mul_right (W + (tw + 1) * (tw + 1) + 1) hle; wr_omega
    have hmul := Nat.mul_le_mul hpow hlin
    wr_omega
  have hm := bkSetRel_meets
    (Trel := fun m tw W => K * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1))
    hp hK hmono
  refine hm.withCost_mono fun ⟨tw, W, qs, _⟩ _ => ?_
  dsimp only
  wr_set M := bkMaxNodes W
  wr_set S := M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1
  have hS_pos : 1 ≤ S := by dsimp only [S]; wr_omega
  have h44 : 44 ≤ 44 * S := Nat.le_mul_of_pos_right 44 hS_pos
  have h120 : 120 ≤ 120 * S := Nat.le_mul_of_pos_right 120 hS_pos
  have h1 : qs.length * (K * S + 44) ≤ qs.length * ((K + 44) * S) := by
    refine Nat.mul_le_mul_left qs.length ?_
    have : (K + 44) * S = K * S + 44 * S := by ring
    wr_omega
  have h3 : (K + 164) * ((qs.length + 1) * S) =
      qs.length * ((K + 164) * S) + (K + 164) * S := by ring
  have h4 : qs.length * ((K + 44) * S) ≤ qs.length * ((K + 164) * S) :=
    Nat.mul_le_mul_left qs.length (Nat.mul_le_mul_right S (by wr_omega))
  have h5 : 120 ≤ (K + 164) * S := by
    have : 120 * S ≤ (K + 164) * S := Nat.mul_le_mul_right S (by wr_omega)
    wr_omega
  wr_omega

private theorem bkSetInsert_unif (K1 K2 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f hasIsoP copySliceP : ℕ},
      prog.procs[f]? = some (bkSetInsert hasIsoP copySliceP) →
      Meets ws prog hasIsoP ((bkSetRelSpec ws 0).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        K1 * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K2 * (x.2.2.2.2 + 1)) →
      Meets ws prog f ((bkSetInsertSpec ws).withCost fun ⟨tw, W, qs, _, _⟩ _ =>
        let M := bkMaxNodes W
        K * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) +
          bkStateWords tw W + 1)) := by
  refine ⟨K1 + K2 + 80, fun hp hK1 hK2 => ?_⟩
  have hm := bkSetInsert_meets
    (Tiso := fun tw W len =>
      let M := bkMaxNodes W
      K1 * ((len + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1)))
    (Tcs := fun n => K2 * (n + 1)) hp hK1 hK2
  refine hm.withCost_mono fun ⟨tw, W, qs, _, _⟩ _ => ?_
  dsimp only
  wr_set M := bkMaxNodes W
  wr_set A := (qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1)
  wr_set B := bkStateWords tw W + 1
  have h1 : K1 * A ≤ K1 * (A + B) := Nat.mul_le_mul_left K1 (by wr_omega)
  have h2 : K2 * B ≤ K2 * (A + B) := Nat.mul_le_mul_left K2 (by wr_omega)
  have h3 : 80 ≤ 80 * (A + B) := Nat.le_mul_of_pos_right 80 (by dsimp only [B]; wr_omega)
  have hsum : (K1 + K2 + 80) * (A + B) = K1 * (A + B) + K2 * (A + B) + 80 * (A + B) := by ring
  have hAB : A + bkStateWords tw W + 1 = A + B := by dsimp only [B]; wr_omega
  rw [hAB]; wr_omega

/-- Uniform-constant verification of `bkSetMod`. -/
theorem bkSetMod_meets_unif :
    ∃ Kiso Kle Kins Kacc Kob Ksob Kls : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      bkSetMod.Placed prog idx →
      Meets ws prog (idx "bkSetHasIso") ((bkSetRelSpec ws 0).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        Kiso * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) ∧
      Meets ws prog (idx "bkSetHasLe") ((bkSetRelSpec ws 1).withCost fun ⟨tw, W, qs, _⟩ _ =>
        let M := bkMaxNodes W
        Kle * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1))) ∧
      Meets ws prog (idx "bkSetInsert") ((bkSetInsertSpec ws).withCost fun ⟨tw, W, qs, _, _⟩ _ =>
        let M := bkMaxNodes W
        Kins * ((qs.length + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) +
          bkStateWords tw W + 1)) ∧
      Meets ws prog (idx "bkAccept") ((bkAcceptSpec ws).withCost fun ⟨_, _, qs, _⟩ _ =>
        Kacc * (qs.length + 1)) ∧
      Meets ws prog (idx "bkFillOdoBounds") ((bkFillOdoBoundsSpec ws).withCost fun (tw, W, _, m) _ =>
        Kob * (m * (bkNodeWords tw W + 1) + 1)) ∧
      Meets ws prog (idx "bkFillSeqOdoBounds") ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ =>
        Ksob * (m * (tw + 1) + 1)) ∧
      Meets ws prog (idx "bkLoadSeqs") ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ =>
        Kls * (m * (tw + 1) + 1)) := by
  obtain ⟨_, Kciso, Kcle, _, _, hchk⟩ := bkChecksMod_meets_unif
  obtain ⟨Kiso, hKiso⟩ := bkSetRel_unif 0 Kciso
  obtain ⟨Kle, hKle⟩ := bkSetRel_unif 1 Kcle
  obtain ⟨Kins, hKins⟩ := bkSetInsert_unif Kiso 21
  refine ⟨Kiso, Kle, Kins, 50, 60 + 40, 236 + 36, 5 * 21 + 50,
    fun {ws prog idx} ha ht hc hk hp => ?_⟩
  have ⟨_, hciso, hcle, _, _⟩ := hchk (ws := ws) ha ht hc hk
  have hcs := copySlice_meets_unif (w := ws) ha
  have hiso := hKiso (hp "bkSetHasIso" (fun i => bkSetRel (i "bkCharIso")) (by first | mem_step | simp [bkSetMod])) hciso
  have hle := hKle (hp "bkSetHasLe" (fun i => bkSetRel (i "bkCharLe")) (by first | mem_step | simp [bkSetMod])) hcle
  have hins := hKins (hp "bkSetInsert" (fun i => bkSetInsert (i "bkSetHasIso") (i "copySlice"))
    (by first | mem_step | simp [bkSetMod])) hiso hcs
  have hacc : Meets ws prog (idx "bkAccept")
      ((bkAcceptSpec ws).withCost fun ⟨_, _, qs, _⟩ _ => 50 * (qs.length + 1)) :=
    (bkAccept_meets (hp "bkAccept" (fun _ => bkAccept) (by first | mem_step | simp [bkSetMod]))).withCost_mono
      fun ⟨_, _, qs, _⟩ _ => by dsimp only; wr_omega
  have hnb : Meets ws prog (idx "bkFillNodeBounds")
      ((bkFillNodeBoundsSpec ws).withCost fun (tw, W, _, _) _ => 60 * (bkNodeWords tw W + 1)) :=
    (bkFillNodeBounds_meets (hp "bkFillNodeBounds" (fun _ => bkFillNodeBounds)
      (by first | mem_step | simp [bkSetMod]))).withCost_mono fun (tw, W, _, _) _ => by dsimp only; wr_omega
  have hob : Meets ws prog (idx "bkFillOdoBounds")
      ((bkFillOdoBoundsSpec ws).withCost fun (tw, W, _, m) _ =>
        (60 + 40) * (m * (bkNodeWords tw W + 1) + 1)) :=
    (bkFillOdoBounds_meets (Tnb := fun tw W => 60 * (bkNodeWords tw W + 1))
      (hp "bkFillOdoBounds" (fun i => bkFillOdoBounds (i "bkFillNodeBounds")) (by first | mem_step | simp [bkSetMod]))
      hnb).withCost_mono fun (tw, W, _, m) _ => by
      dsimp only
      wr_set S := bkNodeWords tw W + 1
      have h1 : m * (60 * S + 32) ≤ 92 * (m * S) := by
        have := Nat.mul_le_mul_left m (show 60 * S + 32 ≤ 92 * S by dsimp only [S]; wr_omega)
        wr_nlinarith
      wr_nlinarith
  have hsnb : Meets ws prog (idx "bkFillSeqNodeBounds")
      ((bkFillSeqNodeBoundsSpec ws).withCost fun tw _ => 236 * (tw + 1)) :=
    (bkFillSeqNodeBounds_meets (hp "bkFillSeqNodeBounds" (fun _ => bkFillSeqNodeBounds)
      (by first | mem_step | simp [bkSetMod]))).withCost_mono fun tw _ => by wr_omega
  have hsob : Meets ws prog (idx "bkFillSeqOdoBounds")
      ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ =>
        (236 + 36) * (m * (tw + 1) + 1)) :=
    (bkFillSeqOdoBounds_meets (Tsn := fun tw => 236 * (tw + 1))
      (hp "bkFillSeqOdoBounds" (fun i => bkFillSeqOdoBounds (i "bkFillSeqNodeBounds"))
        (by first | mem_step | simp [bkSetMod])) hsnb).withCost_mono fun (tw, m) _ => by
      dsimp only
      have h1 : m * (236 * (tw + 1) + 30) ≤ 266 * (m * (tw + 1)) := by
        have := Nat.mul_le_mul_left m (show 236 * (tw + 1) + 30 ≤ 266 * (tw + 1) by wr_omega)
        wr_nlinarith
      wr_nlinarith
  have hls : Meets ws prog (idx "bkLoadSeqs")
      ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ =>
        (5 * 21 + 50) * (m * (tw + 1) + 1)) :=
    (bkLoadSeqs_meets (Tcs := fun n => 21 * (n + 1))
      (hp "bkLoadSeqs" (fun i => bkLoadSeqs (i "copySlice")) (by first | mem_step | simp [bkSetMod])) hcs).withCost_mono
      fun (_, _, tw, _, m) _ => by
      dsimp only
      have h1 : m * (21 * (2 * tw + 4 + 1) + 40) ≤ (5 * 21 + 40) * (m * (tw + 1)) := by
        have := Nat.mul_le_mul_left m (show 21 * (2 * tw + 4 + 1) + 40 ≤ (5 * 21 + 40) * (tw + 1) by wr_omega)
        wr_nlinarith
      wr_nlinarith
  exact ⟨hiso, hle, hins, hacc, hob, hsob, hls⟩

end MinorDecomp.Dyn
