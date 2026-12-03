module

public import MinorDecomp.Dyn.WramDynOpsUnifCl1
public import MinorDecomp.Dyn.WramDynLayout
public import MinorDecomp.Dyn.WramDynOpsPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform-Constant Closure Automaton, Witness, and Dynamic TD Verification (`WramDynOpsUnifCl2`)

Completes the uniform-constant lifting begun in `WramDynOpsUnifCl1.lean` for all procedures
invoked by `dynInit`, `dynDelEdge`, `dynFlipColor`, and `dynQuery`:

1. Closure automaton (`clAutMod`): `clEval_meets_unif` with constant `kClEval`.
2. Closure automaton wrapper (`clAutWrapMod`): `clAutEvalWrap_meets_unif` with constant
   `kClAutWrap`.
3. Bottom-up prefix rebuilds (`prefixDataMod`, `prefixDriverMod`, `witnessAutMod`,
   `witnessEvalMod`, `witPrefixMod`): `clRebuildBottomUp_meets_unif` (`kClRebuild`) and
   `witRebuildBottomUp_meets_unif` (`kWitRebuild`).
4. Dynamic TD and path helpers (`witnessAutMod`, `dynTDMod`, `WramDynOpsPath`):
   `witExtract_meets_unif`, `tdFlipVertexColor_meets_unif`, `tdPathToRootH_meets_unif`,
   and `dynClearEdgeH_meets_unif`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso

/-! ## Section 1: Uniform Constants for `clAutMod` (`clEval`) -/

section ClAutUnif

/-- Uniform multiplicative constant for `clFilterSub`. -/
def kClFilterSub : ℕ := 60
/-- Uniform multiplicative constant for `clEnumStep`. -/
def kClEnumStep : ℕ :=
  4 * kClSortedUnion2 + 10 * kUnifCopy + 60 * kClFwAll + 20 * kClExtractTorso + kClCandInsert + 150
/-- Uniform multiplicative constant for `clEnumIter`. -/
def kClEnumIter : ℕ := 2 * kClFilterSub + 4 * kClSortedUnion2 + kClEnumStep + 100
/-- Uniform multiplicative constant for `clEnumSubsets`. -/
def kClEnumSubsets : ℕ := 4 * kUnifFill + kClEnumIter + 2 * kUnifOdo + 300
/-- Uniform multiplicative constant for `clTransZStep`. -/
def kClTransZStep : ℕ :=
  4 * kClSortedDiff + 8 * kClSortedUnion2 + 25 * kClFillCombAdj + kClEnumSubsets + 160
/-- Uniform multiplicative constant for `clTransZLoop`. -/
def kClTransZLoop : ℕ := kClTransZStep + 160
/-- Uniform multiplicative constant for `clTrans`. -/
def kClTrans : ℕ := kClSortedDiff + kClTransZLoop + 200
/-- Uniform multiplicative constant for `clEval`. -/
def kClEval : ℕ := 6 * kUnifFill + kClTrans + 100

private theorem clFilterSub_meets_const {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clFilterSub) :
    Meets ws prog f ((clFilterSubSpec ws).withCost fun (bSub, _, _) _ => 60 * (bSub.length + 1)) :=
  (clFilterSub_meets hp).withCost_mono fun (bSub, _, _) _ => by dsimp only; wr_omega

private theorem clEnumStep_meets_const {ws : ℕ} {prog : Program}
    {f unionP copyP fwAllP extractP insertP K1 K2 K3 K4 K5 : ℕ}
    (hp : prog.procs[f]? = some (clEnumStep unionP copyP fwAllP extractP insertP))
    (hK1 : Meets ws prog unionP
      ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => K1 * (as.length + bs.length + 1)))
    (hK2 : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => K2 * (xs.length + 1)))
    (hK3 : Meets ws prog fwAllP
      ((clFwAllSpec ws).withCost fun (_, vList, A) _ =>
        K3 * (vList.length * (vList.length * (vList.length + 1) + A.card + 1) + 1)))
    (hK4 : Meets ws prog extractP
      ((clExtractTorsoSpec ws).withCost fun (c, ell, _, vList, A, _) _ =>
        let M := clMaxVerts c ell
        K4 * (A.card * (A.card + 1) * (vList.length + 1) + M * M + 1)))
    (hK5 : Meets ws prog insertP
      ((clCandInsertSpec ws).withCost fun (c, ell, X, qs, _, _) _ =>
        K5 * ((qs.length + 1) * clFixBndIsoCost c ell X.card))) :
    Meets ws prog f
      ((clEnumStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ =>
        (4 * K1 + 10 * K2 + 60 * K3 + 20 * K4 + K5 + 150) * clEnumStepCost c ell) := by
  have hm := clEnumStep_meets
    (Tunion := fun a b => K1 * (a + b + 1))
    (Tcopy := fun n => K2 * (n + 1))
    (Tfw := fun n a => K3 * (n * (n * (n + 1) + a + 1) + 1))
    (Text := fun c ell n a =>
      K4 * (a * (a + 1) * (n + 1) + clMaxVerts c ell * clMaxVerts c ell + 1))
    (Tins := fun c ell lx len => K5 * ((len + 1) * clFixBndIsoCost c ell lx))
    hp hK1 hK2 hK3 hK4 hK5
    (fun _ _ _ _ ha hb => Nat.mul_le_mul_left K1 (by wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left K2 (by wr_omega))
    (fun n1 n2 a1 a2 hn ha => Nat.mul_le_mul_left K3 (by
      have h1 : n1 * (n1 + 1) ≤ n2 * (n2 + 1) := Nat.mul_le_mul hn (by wr_omega)
      have h2 := Nat.mul_le_mul hn (show n1 * (n1 + 1) + a1 + 1 ≤ n2 * (n2 + 1) + a2 + 1 by wr_omega)
      wr_omega))
    (fun c ell n1 n2 a1 a2 hn ha => Nat.mul_le_mul_left K4 (by
      have h1 : a1 * (a1 + 1) ≤ a2 * (a2 + 1) := Nat.mul_le_mul ha (by wr_omega)
      have h2 := Nat.mul_le_mul h1 (show n1 + 1 ≤ n2 + 1 by wr_omega)
      wr_omega))
    (fun c ell x1 x2 l1 l2 hx hl => Nat.mul_le_mul_left K5 (by
      apply Nat.mul_le_mul (by wr_omega)
      unfold clFixBndIsoCost; dsimp only
      have h1 : clMaxVerts c ell * (clMaxVerts c ell + x1 + 1) ≤
          clMaxVerts c ell * (clMaxVerts c ell + x2 + 1) :=
        Nat.mul_le_mul_left _ (by wr_omega)
      wr_omega))
  refine hm.withCost_mono fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ => ?_
  dsimp only [clEnumStepCost]
  wr_set M := clMaxVerts c ell
  wr_set S := clMaxStates c ell
  wr_set B := (S + 1) * clFixBndIsoCost c ell M + M * M * M + 1
  have hM_pos : 1 ≤ M := clMaxVerts_pos c ell
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM2_le_M3 : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM_pos
  have hB_pos : 1 ≤ B := by wr_omega
  have h1 : M + M + 1 ≤ 4 * B := by dsimp only [B]; wr_omega
  have h2 : 9 * M * M + 1 ≤ 10 * B := by
    have : 9 * M * M = 9 * (M * M) := by ring
    dsimp only [B]; wr_omega
  have h3 : 3 * M * (3 * M * (3 * M + 1) + M + 1) + 1 ≤ 60 * B := by
    have : 3 * M * (3 * M * (3 * M + 1) + M + 1) + 1 =
        27 * (M * M * M) + 12 * (M * M) + 3 * M + 1 := by ring
    dsimp only [B]; wr_omega
  have h4 : M * (M + 1) * (3 * M + 1) + M * M + 1 ≤ 20 * B := by
    have : M * (M + 1) * (3 * M + 1) + M * M + 1 =
        3 * (M * M * M) + 5 * (M * M) + M + 1 := by ring
    dsimp only [B]; wr_omega
  have c1 := Nat.mul_le_mul_left K1 h1
  have c2 := Nat.mul_le_mul_left K2 h2
  have c3 := Nat.mul_le_mul_left K3 h3
  have c4 := Nat.mul_le_mul_left K4 h4
  have c5 := Nat.mul_le_mul_left K5 (show (S + 1) * clFixBndIsoCost c ell M ≤ B by wr_omega)
  have h120 : 120 ≤ 150 * B := by wr_omega
  wr_nlinarith

private theorem clEnumIter_meets_const {ws : ℕ} {prog : Program}
    {f filterSubP unionP stepP K3 K4 K5 : ℕ}
    (hp : prog.procs[f]? = some (clEnumIter filterSubP unionP stepP))
    (hK3 : Meets ws prog filterSubP
      ((clFilterSubSpec ws).withCost fun (bSub, _, _) _ => K3 * (bSub.length + 1)))
    (hK4 : Meets ws prog unionP
      ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => K4 * (as.length + bs.length + 1)))
    (hK5 : Meets ws prog stepP
      ((clEnumStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ =>
        K5 * clEnumStepCost c ell)) :
    Meets ws prog f
      ((clEnumIterSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ =>
        (2 * K3 + 4 * K4 + K5 + 100) * clEnumStepCost c ell) := by
  have hm := clEnumIter_meets
    (Tfilt := fun n => K3 * (n + 1))
    (Tunion := fun a b => K4 * (a + b + 1))
    (Tstep := fun c ell => K5 * clEnumStepCost c ell)
    hp hK3 hK4 hK5
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
    (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ => ?_
  dsimp only [clEnumStepCost]
  wr_set M := clMaxVerts c ell
  wr_set S := clMaxStates c ell
  wr_set B := (S + 1) * clFixBndIsoCost c ell M + M * M * M + 1
  have hM_pos : 1 ≤ M := clMaxVerts_pos c ell
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM2_le_M3 : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM_pos
  have hB_pos : 1 ≤ B := by wr_omega
  have h1 : M + 1 ≤ 2 * B := by wr_omega
  have h2 : M + 2 * M + 1 ≤ 4 * B := by wr_omega
  have c3 : K3 * (M + 1) ≤ 2 * K3 * B := by
    have := Nat.mul_le_mul_left K3 h1; wr_linarith
  have c4 : K4 * (M + 2 * M + 1) ≤ 4 * K4 * B := by
    have := Nat.mul_le_mul_left K4 h2; wr_linarith
  have c0 : 100 ≤ 100 * B := Nat.le_mul_of_pos_right 100 hB_pos
  have hsum : (2 * K3 + 4 * K4 + K5 + 100) * B =
      2 * K3 * B + 4 * K4 * B + K5 * B + 100 * B := by ring
  wr_omega

private theorem clEnumSubsets_meets_const {ws : ℕ} {prog : Program}
    {f fillP iterP odoP K1 K5 K8 : ℕ}
    (hp : prog.procs[f]? = some (clEnumSubsets fillP iterP odoP))
    (hK1 : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)))
    (hK5 : Meets ws prog iterP
      ((clEnumIterSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _, _) _ =>
        K5 * clEnumStepCost c ell))
    (hK8 : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => K8 * (x.1.length + 1))) :
    Meets ws prog f
      ((clEnumSubsetsSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
        (4 * K1 + K5 + 2 * K8 + 300) * clEnumSubsetsCost c ell) := by
  have hm := clEnumSubsets_meets
    (Tfill := fun n => K1 * (n + 1))
    (Titer := fun c ell => K5 * clEnumStepCost c ell)
    (Todo := fun n => K8 * (n + 1))
    hp hK1 hK5 hK8
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun (c, ell, _, _, _, _, _, _, _, _, _) _ => ?_
  dsimp only [clEnumSubsetsCost, clEnumStepCost]
  wr_set M := clMaxVerts c ell
  wr_set S := clMaxStates c ell
  wr_set B := (S + 1) * clFixBndIsoCost c ell M + M * M * M + 1
  have hM_pos : 1 ≤ M := clMaxVerts_pos c ell
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM2_le_M3 : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM_pos
  have hpow_pos : 1 ≤ 2 ^ M := Nat.pow_pos (by wr_omega)
  have hB_pos : 1 ≤ B := by wr_omega
  have hM1_le_2B : M + 1 ≤ 2 * B := by wr_omega
  have hstep_le : K5 * B + K8 * (M + 1) + 100 ≤ (K5 + 2 * K8 + 100) * B := by
    have c8 : K8 * (M + 1) ≤ 2 * K8 * B := by have := Nat.mul_le_mul_left K8 hM1_le_2B; wr_linarith
    have c0 : 100 ≤ 100 * B := Nat.le_mul_of_pos_right 100 hB_pos
    have hsum : (K5 + 2 * K8 + 100) * B = K5 * B + 2 * K8 * B + 100 * B := by ring
    wr_omega
  have hfill_le : 2 * (K1 * (M + 1)) ≤ 4 * K1 * (2 ^ M * B + 1) := by
    have h1 : 2 * (M + 1) ≤ 4 * (2 ^ M * B + 1) := by
      have : B ≤ 2 ^ M * B := Nat.le_mul_of_pos_left B hpow_pos
      wr_omega
    have := Nat.mul_le_mul_left K1 h1
    wr_linarith
  have h180 : 180 ≤ 200 * (2 ^ M * B + 1) := by wr_omega
  have hmain := Nat.mul_le_mul_left (2 ^ M) hstep_le
  have hmain' : 2 ^ M * (K5 * B + K8 * (M + 1) + 100) ≤
      (K5 + 2 * K8 + 100) * (2 ^ M * B + 1) := by
    have : 2 ^ M * ((K5 + 2 * K8 + 100) * B) = (K5 + 2 * K8 + 100) * (2 ^ M * B) := by ring
    have : (K5 + 2 * K8 + 100) * (2 ^ M * B) ≤ (K5 + 2 * K8 + 100) * (2 ^ M * B + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have htot : (4 * K1 + K5 + 2 * K8 + 300) * (2 ^ M * B + 1) =
      4 * K1 * (2 ^ M * B + 1) + (K5 + 2 * K8 + 100) * (2 ^ M * B + 1) +
      200 * (2 ^ M * B + 1) := by ring
  wr_omega

private theorem clTransZStep_meets_const {ws : ℕ} {prog : Program}
    {f diffP unionP fillCombP enumP K1 K2 K3 K4 : ℕ}
    (hp : prog.procs[f]? = some (clTransZStep diffP unionP fillCombP enumP))
    (hK1 : Meets ws prog diffP
      ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => K1 * (as.length * (bs.length + 1) + 1)))
    (hK2 : Meets ws prog unionP
      ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => K2 * (as.length + bs.length + 1)))
    (hK3 : Meets ws prog fillCombP
      ((clFillCombAdjSpec ws).withCost fun (_, _, _, M, vList) _ =>
        K3 * (M * (M + 1) * (vList.length + 1) + vList.length * vList.length + 1)))
    (hK4 : Meets ws prog enumP
      ((clEnumSubsetsSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
        K4 * clEnumSubsetsCost c ell)) :
    Meets ws prog f
      ((clTransZStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
        (4 * K1 + 8 * K2 + 25 * K3 + K4 + 160) * clTransZStepCost c ell) := by
  have hm := clTransZStep_meets
    (Tdiff := fun a b => K1 * (a * (b + 1) + 1))
    (Tunion := fun a b => K2 * (a + b + 1))
    (Tcomb := fun M n => K3 * (M * (M + 1) * (n + 1) + n * n + 1))
    (Tenum := fun c ell => K4 * clEnumSubsetsCost c ell)
    hp hK1 hK2 hK3 hK4
    (fun a1 a2 b1 b2 ha hb => Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul ha (show b1 + 1 ≤ b2 + 1 by wr_omega); wr_omega))
    (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left _ (by wr_omega))
    (fun M n1 n2 hn => Nat.mul_le_mul_left _ (by
      have h1 := Nat.mul_le_mul_left (M * (M + 1)) (show n1 + 1 ≤ n2 + 1 by wr_omega)
      have h2 := Nat.mul_le_mul hn hn
      wr_omega))
  refine hm.withCost_mono fun (c, ell, _, _, _, _, _, _, _, _, _) _ => ?_
  dsimp only [clTransZStepCost]
  wr_set M := clMaxVerts c ell
  wr_set B := clEnumSubsetsCost c ell + M * M * M + 1
  have hM_pos : 1 ≤ M := clMaxVerts_pos c ell
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM2_le_M3 : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM_pos
  have hB_pos : 1 ≤ B := by wr_omega
  have h1 : M * (M + 1) + 1 ≤ 4 * B := by
    have : M * (M + 1) + 1 = M * M + M + 1 := by ring
    wr_omega
  have h2 : (M + M + 1) + (2 * M + M + 1) ≤ 8 * B := by wr_omega
  have h3 : M * (M + 1) * (3 * M + 1) + 3 * M * (3 * M) + 1 ≤ 25 * B := by
    have : M * (M + 1) * (3 * M + 1) + 3 * M * (3 * M) + 1 =
        3 * (M * M * M) + 13 * (M * M) + M + 1 := by ring
    wr_omega
  have c1 := Nat.mul_le_mul_left K1 h1
  have c2 : K2 * (M + M + 1) + K2 * (2 * M + M + 1) ≤ 8 * K2 * B := by
    have := Nat.mul_le_mul_left K2 h2; wr_linarith
  have c3 := Nat.mul_le_mul_left K3 h3
  have c4 := Nat.mul_le_mul_left K4 (show clEnumSubsetsCost c ell ≤ B by wr_omega)
  have c0 : 120 ≤ 160 * B := by wr_omega
  wr_nlinarith

private theorem clTransZLoop_meets_const {ws : ℕ} {prog : Program} {f stepP K : ℕ}
    (hp : prog.procs[f]? = some (clTransZLoop stepP))
    (hK : Meets ws prog stepP
      ((clTransZStepSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
        K * clTransZStepCost c ell)) :
    Meets ws prog f
      ((clTransZLoopSpec ws).withCost fun (c, ell, _, _, _, _, _, qzs, _, _, _) _ =>
        (K + 160) * clTransZLoopCost c ell qzs.length) := by
  have hm := clTransZLoop_meets (Tstep := fun c ell => K * clTransZStepCost c ell) hp hK
  refine hm.withCost_mono fun (c, ell, _, _, _, _, _, qzs, _, _, _) _ => ?_
  dsimp only [clTransZLoopCost, clTransZStepCost]
  wr_set B := clEnumSubsetsCost c ell + clMaxVerts c ell * clMaxVerts c ell * clMaxVerts c ell + 1
  have hB_pos : 1 ≤ B := by wr_omega
  have h1 : K * B + 80 ≤ (K + 80) * B := by
    have : 80 ≤ 80 * B := Nat.le_mul_of_pos_right 80 hB_pos
    have : (K + 80) * B = K * B + 80 * B := by ring
    wr_omega
  have hmain := Nat.mul_le_mul_left qzs.length h1
  have h80 : 80 ≤ 80 * (qzs.length * B + 1) := by wr_omega
  wr_nlinarith

private theorem clTrans_meets_const {ws : ℕ} {prog : Program} {f diffP transZLoopP K1 K2 : ℕ}
    (hp : prog.procs[f]? = some (clTrans diffP transZLoopP))
    (hK1 : Meets ws prog diffP
      ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => K1 * (as.length * (bs.length + 1) + 1)))
    (hK2 : Meets ws prog transZLoopP
      ((clTransZLoopSpec ws).withCost fun (c, ell, _, _, _, _, _, qzs, _, _, _) _ =>
        K2 * clTransZLoopCost c ell qzs.length)) :
    Meets ws prog f
      ((clTransSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
        (K1 + K2 + 200) * clEvalCost c ell) := by
  have hm := clTrans_meets
    (Tdiff := fun a b => K1 * (a * (b + 1) + 1))
    (Tz := fun c ell lenZ => K2 * clTransZLoopCost c ell lenZ)
    hp hK1 hK2
    (fun a1 a2 b1 b2 ha hb => Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul ha (show b1 + 1 ≤ b2 + 1 by wr_omega); wr_omega))
    (fun c ell l1 l2 hl => Nat.mul_le_mul_left _ (by
      unfold clTransZLoopCost
      have := Nat.mul_le_mul_right
        (clEnumSubsetsCost c ell + clMaxVerts c ell * clMaxVerts c ell * clMaxVerts c ell + 1) hl
      wr_omega))
  refine hm.withCost_mono fun (c, ell, _, _, _, _, _, _, _, _, _) _ => ?_
  dsimp only [clEvalCost]
  wr_set M := clMaxVerts c ell
  wr_set S := clMaxStates c ell
  wr_set B := clTransZLoopCost c ell S + M * (M + 1) + 1
  have hB_pos : 1 ≤ B := by wr_omega
  have h1 : K1 * (M * (M + 1) + 1) +
      S * (K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 80) + 120 ≤
      (S + 1) * (K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 200) := by
    have : (S + 1) * (K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 200) =
        K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 200 +
        S * (K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 200) := by ring
    have hS : S * (K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 80) ≤
        S * (K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 200) :=
      Nat.mul_le_mul_left S (by wr_omega)
    wr_omega
  have h2 : K1 * (M * (M + 1) + 1) + K2 * clTransZLoopCost c ell S + 200 ≤
      (K1 + K2 + 200) * B := by
    have c1 := Nat.mul_le_mul_left K1 (show M * (M + 1) + 1 ≤ B by wr_omega)
    have c2 := Nat.mul_le_mul_left K2 (show clTransZLoopCost c ell S ≤ B by wr_omega)
    have c0 : 200 ≤ 200 * B := Nat.le_mul_of_pos_right 200 hB_pos
    wr_nlinarith
  have h3 := Nat.mul_le_mul_left (S + 1) h2
  wr_linarith

private theorem clEval_meets_const {ws : ℕ} {prog : Program} {f fillP transP K1 K2 : ℕ}
    (hp : prog.procs[f]? = some (clEval fillP transP))
    (hK1 : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)))
    (hK2 : Meets ws prog transP
      ((clTransSpec ws).withCost fun (c, ell, _, _, _, _, _, _, _, _, _) _ =>
        K2 * clEvalCost c ell)) :
    Meets ws prog f
      ((clEvalSpec ws).withCost fun (_, c, ell, _, _, _, _, _, _, _, _, _) _ =>
        (6 * K1 + K2 + 100) * clEvalCost c ell) := by
  have hm := clEval_meets
    (Tfill := fun n => K1 * (n + 1))
    (Ttr := fun c ell => K2 * clEvalCost c ell)
    hp hK1 hK2
  refine hm.withCost_mono fun (_, c, ell, _, _, _, _, _, _, _, _, _) _ => ?_
  dsimp only [clEvalCost]
  wr_set M := clMaxVerts c ell
  wr_set S := clMaxStates c ell
  wr_set B := clTransZLoopCost c ell S + M * (M + 1) + 1
  have hM_pos : 1 ≤ M := clMaxVerts_pos c ell
  have hE_le : clEntryWords c ell + 1 ≤ 3 * B := by
    have hE_eq : clEntryWords c ell + 1 = M * (M + 1) + 3 := by
      unfold clEntryWords; dsimp only [M]; ring
    wr_omega
  have hB_le : B ≤ (S + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos S)
  have h1 : 2 * (K1 * (clEntryWords c ell + 1)) ≤ 6 * K1 * ((S + 1) * B) := by
    have := Nat.mul_le_mul_left K1
      (show 2 * (clEntryWords c ell + 1) ≤ 6 * ((S + 1) * B) by wr_omega)
    wr_linarith
  have h100 : 100 ≤ 100 * ((S + 1) * B) := by wr_omega
  wr_nlinarith

/-- Uniform-constant verification of `"clEval"` in `clAutMod`. -/
theorem clEval_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hc : clCoreMod.Placed prog idx) (hto : clTorsoMod.Placed prog idx)
    (hau : clAutMod.Placed prog idx) :
    Meets ws prog (idx "clEval")
      ((clEvalSpec ws).withCost fun (_, c, ell, _, _, _, _, _, _, _, _, _) _ =>
        kClEval * clEvalCost c ell) := by
  have hcopy := copy_meets_unif (ws := ws) ha
  have hfill := fill_meets_unif (ws := ws) ha
  have hodo := odoNext_meets_unif (ws := ws) ht
  have hcore := clCoreMod_meets_unif (ws := ws) ha ht hc
  have htor := clTorsoMod_meets_unif (ws := ws) ha ht hc hto
  have hdiff := hcore.2.1
  have hunion := hcore.2.2.1
  have hcomb := htor.1
  have hfw := htor.2.1
  have hext := htor.2.2.1
  have hins := htor.2.2.2
  have hfilt := clFilterSub_meets_const (ws := ws)
    (hau "clFilterSub" (fun _ => clFilterSub) (by simp [clAutMod]))
  have hstep := clEnumStep_meets_const (ws := ws)
    (hau "clEnumStep" (fun i => clEnumStep (i "clSortedUnion2") (i "copy") (i "clFwAll")
      (i "clExtractTorso") (i "clCandInsert")) (by simp [clAutMod]))
    hunion hcopy hfw hext hins
  have hiter := clEnumIter_meets_const (ws := ws)
    (hau "clEnumIter" (fun i => clEnumIter (i "clFilterSub") (i "clSortedUnion2") (i "clEnumStep"))
      (by simp [clAutMod]))
    hfilt hunion hstep
  have henum := clEnumSubsets_meets_const (ws := ws)
    (hau "clEnumSubsets" (fun i => clEnumSubsets (i "fill") (i "clEnumIter") (i "odoNext"))
      (by simp [clAutMod]))
    hfill hiter hodo
  have hzstep := clTransZStep_meets_const (ws := ws)
    (hau "clTransZStep" (fun i => clTransZStep (i "clSortedDiff") (i "clSortedUnion2")
      (i "clFillCombAdj") (i "clEnumSubsets")) (by simp [clAutMod]))
    hdiff hunion hcomb henum
  have hz := clTransZLoop_meets_const (ws := ws)
    (hau "clTransZLoop" (fun i => clTransZLoop (i "clTransZStep")) (by simp [clAutMod]))
    hzstep
  have htr := clTrans_meets_const (ws := ws)
    (hau "clTrans" (fun i => clTrans (i "clSortedDiff") (i "clTransZLoop")) (by simp [clAutMod]))
    hdiff hz
  exact clEval_meets_const (ws := ws)
    (hau "clEval" (fun i => clEval (i "fill") (i "clTrans")) (by simp [clAutMod]))
    hfill htr

end ClAutUnif

/-! ## Section 2: Uniform Constants for Closure Wrapper, Witness Eval, and Prefix Rebuilds -/

section RebuildUnif

/-- Uniform multiplicative constant for `clAutEvalWrap`. -/
def kClAutWrap : ℕ := kUnifFill + 2 * kUnifCopy + kClEval + 300

/-- Uniform-constant verification of `"clAutEvalWrap"` in `clAutWrapMod`. -/
theorem clAutEvalWrap_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hclC : clCoreMod.Placed prog idx) (hclT : clTorsoMod.Placed prog idx)
    (hclA : clAutMod.Placed prog idx) (hw : clAutWrapMod.Placed prog idx)
    (c : ℕ) :
    Meets ws prog (idx "clAutEvalWrap")
      ((tdAutEvalSpec ws (fun ell => closureAutomaton c ell)
        (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
        kClAutWrap * clEvalCost c d.ell) := by
  have hcopy := copy_meets_unif (ws := ws) ha
  have hfill := fill_meets_unif (ws := ws) ha
  have hcl := clEval_meets_unif (ws := ws) ha ht hclC hclT hclA
  have hwid := clWidenAdj_meets
    (hw "clWidenAdj" (fun i => clWidenAdj (i "fill") (i "copy")) (by simp [clAutWrapMod]))
    hfill hcopy
  have hpos := clAutEvalWrapPos_meets (c := c)
    (hw "clAutEvalWrapPos" (fun i => clAutEvalWrapPos (i "clEval")) (by simp [clAutWrapMod])) hcl
  have hwrap := clAutEvalWrap_meets (c := c)
    (hw "clAutEvalWrap" (fun i => clAutEvalWrap (i "clWidenAdj") (i "clEval")
      (i "clAutEvalWrapPos")) (by simp [clAutWrapMod]))
    hwid hcl hpos
  refine hwrap.withCost_mono fun d _ => ?_
  have hM2_le : clMaxVerts c d.ell * clMaxVerts c d.ell + 1 ≤ clEvalCost c d.ell := by
    unfold clEvalCost
    wr_set M := clMaxVerts c d.ell
    have h1 : M * M + 1 ≤ M * (M + 1) + 1 := by wr_nlinarith
    have h2 : M * (M + 1) + 1 ≤
        clTransZLoopCost c d.ell (clMaxStates c d.ell) + M * (M + 1) + 1 := by wr_omega
    exact le_trans h1 (le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hpos' : 1 ≤ clEvalCost c d.ell := by wr_omega
  dsimp only [kClAutWrap]
  wr_nlinarith

/-- Uniform-constant verification of `"witEval"` in `witnessEvalMod` (constant `1`). -/
theorem witEval_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : witnessAutMod.Placed prog idx) (he : witnessEvalMod.Placed prog idx)
    (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    Meets ws prog (idx "witEval")
      ((tdAutEvalSpec ws (witAutFamily ℓ₀ numColors vcol A)
        (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
        (witExtraPre ℓ₀ n numColors A ws)).withCost fun _ _ =>
        1 * witEvalCost ℓ₀ A.numStates) := by
  have hrun := witRunChain_meets (ws := ws)
    (ha "witRunChain" (fun _ => witRunChain) (by simp [witnessAutMod]))
  have hmin := witMinUpdate_meets (ws := ws)
    (ha "witMinUpdate" (fun _ => witMinUpdate) (by simp [witnessAutMod]))
  have henc := witEncodeLocalCol_meets (ws := ws)
    (ha "witEncodeLocalCol" (fun _ => witEncodeLocalCol) (by simp [witnessAutMod]))
  have hdec := witDecodePi_meets (ws := ws)
    (he "witDecodePi" (fun _ => witDecodePi) (by simp [witnessEvalMod]))
  have hidx := witIdxInSorted_meets (ws := ws)
    (he "witIdxInSorted" (fun _ => witIdxInSorted) (by simp [witnessEvalMod]))
  have hclt := witChildLt_meets (ws := ws)
    (he "witChildLt" (fun _ => witChildLt) (by simp [witnessEvalMod]))
  have hext := witExtendCol_meets (ws := ws)
    (he "witExtendCol" (fun i => witExtendCol (i "witIdxInSorted")) (by simp [witnessEvalMod])) hidx
  have hrest := witRestrictEncode_meets (ws := ws)
    (he "witRestrictEncode" (fun i => witRestrictEncode (i "witIdxInSorted")
      (i "witEncodeLocalCol")) (by simp [witnessEvalMod]))
    hidx henc
  have hbag := witBagCode_meets (ws := ws)
    (he "witBagCode" (fun _ => witBagCode) (by simp [witnessEvalMod]))
  have hborn := witFillBorn_meets (ws := ws)
    (he "witFillBorn" (fun _ => witFillBorn) (by simp [witnessEvalMod]))
  have hedg := witFillEdges_meets (ws := ws)
    (he "witFillEdges" (fun _ => witFillEdges) (by simp [witnessEvalMod]))
  have hub := witUpdateBorn_meets (ws := ws)
    (he "witUpdateBorn" (fun i => witUpdateBorn (i "witRunChain") (i "witMinUpdate"))
      (by simp [witnessEvalMod]))
    hrun hmin
  have huc1 := witUpdateChild1_meets (ws := ws)
    (he "witUpdateChild1" (fun i => witUpdateChild1 (i "witMinUpdate"))
      (by simp [witnessEvalMod]))
    hmin
  have huc2 := witUpdateChild2_meets (ws := ws)
    (he "witUpdateChild2" (fun i => witUpdateChild2 (i "witMinUpdate"))
      (by simp [witnessEvalMod]))
    hmin
  have hfc := witFillConst_meets (ws := ws)
    (he "witFillConst" (fun _ => witFillConst) (by simp [witnessEvalMod]))
  have hprep := witPrepLocal_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witPrepLocal" (fun i => witPrepLocal (i "witDecodePi") (i "witExtendCol") (i "witBagCode")
      (i "witFillBorn") (i "witFillEdges") (i "witRunChain")) (by simp [witnessEvalMod]))
    hdec hext hbag hborn hedg hrun
  have hpi0 := witEvalOnePi0_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi0" (fun i => witEvalOnePi0 (i "witUpdateBorn"))
      (by simp [witnessEvalMod]))
    hub
  have hpi1 := witEvalOnePi1_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi1" (fun i => witEvalOnePi1 (i "witRestrictEncode") (i "witUpdateBorn")
      (i "witUpdateChild1")) (by simp [witnessEvalMod]))
    hrest hub huc1
  have hpi2r := witEvalOnePi2Rows_meets (ws := ws)
    (he "witEvalOnePi2Rows" (fun i => witEvalOnePi2Rows (i "witUpdateBorn")
      (i "witUpdateChild1") (i "witUpdateChild2")) (by simp [witnessEvalMod]))
    hub huc1 huc2
  have hpi2 := witEvalOnePi2_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi2" (fun i => witEvalOnePi2 (i "witRestrictEncode") (i "witEvalOnePi2Rows"))
      (by simp [witnessEvalMod]))
    hrest hpi2r
  have hone := witEvalOnePi_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalOnePi" (fun i => witEvalOnePi (i "witPrepLocal") (i "witFillConst")
      (i "witEvalOnePi0") (i "witEvalOnePi1") (i "witEvalOnePi2")) (by simp [witnessEvalMod]))
    hprep hfc hpi0 hpi1 hpi2
  have hlp := witEvalLoop_meets (ws := ws) (ℓ := ℓ₀) (numColors := numColors)
    (he "witEvalLoop" (fun i => witEvalLoop (i "witEvalOnePi")) (by simp [witnessEvalMod])) hone
  have hev := witEval_meets (ws := ws) (ℓ₀ := ℓ₀) (numColors := numColors) (n := n) (vcol := vcol) A
    (he "witEval" (fun i => witEval (i "witChildLt") (i "witEvalLoop")) (by simp [witnessEvalMod]))
    hclt hlp
  exact hev.withCost_mono fun _ _ => by simp

/-- Uniform multiplicative constant for `tdAdhesion`. -/
def kTdAdh : ℕ := 2 * 80 + 60
/-- Uniform multiplicative constant for `tdRecomputeStats`. -/
def kTdStats : ℕ := 6 * 30 + kTdAdh + 20 + 130
/-- Uniform multiplicative constant for closure `tdRebuildBottomUp`. -/
def kClRebuild : ℕ := kTdStats + 2 * kTdAdh + kClAutWrap + 270
/-- Uniform multiplicative constant for witness `witTdRebuildBottomUp`. -/
def kWitRebuild : ℕ := kTdStats + 2 * kTdAdh + 1 + 270

private theorem tdAdhesion_meets_unif {ws : ℕ} {evalName : String} {prog : Program}
    {idx : String → ℕ} (hpd : (prefixDataMod evalName).Placed prog idx) :
    Meets ws prog (idx "tdAdhesion")
      ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => kTdAdh * (B + 1)) := by
  have hinter : Meets ws prog (idx "tdSortedInter")
      ((tdSortedInterSpec ws).withCost fun (as, bs, _) _ => 80 * (as.length + bs.length + 1)) :=
    (tdSortedInter_meets (hpd "tdSortedInter" (fun _ => tdSortedInter)
      (by simp [prefixDataMod]))).withCost_mono fun (as, bs, _) _ => by dsimp only; wr_omega
  have hm := tdAdhesion_meets (Tinter := fun a b => 80 * (a + b + 1))
    (hpd "tdAdhesion" (fun i => tdAdhesion (i "tdSortedInter")) (by simp [prefixDataMod]))
    hinter (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left 80 (by wr_omega))
  exact hm.withCost_mono fun (_, B, _, _, _, _, _, _) _ => by dsimp only [kTdAdh]; wr_omega

private theorem tdRecomputeStats_meets_unif {ws : ℕ} {evalName : String} {prog : Program}
    {idx : String → ℕ} (hpd : (prefixDataMod evalName).Placed prog idx) :
    Meets ws prog (idx "tdRecomputeStats")
      ((tdRecomputeStatsSpec ws).withCost fun d _ => kTdStats * (d.B + 1)) := by
  have hget : Meets ws prog (idx "tdGetOrZero") ((tdGetOrZeroSpec ws).withCost fun _ _ => 30 * 1) :=
    (tdGetOrZero_meets (hpd "tdGetOrZero" (fun _ => tdGetOrZero)
      (by simp [prefixDataMod]))).withCost_mono fun _ _ => by wr_omega
  have hwcmp : Meets ws prog (idx "tdWriteCmp") ((tdWriteCmpSpec ws).withCost fun _ _ => 20 * 1) :=
    (tdWriteCmp_meets (hpd "tdWriteCmp" (fun _ => tdWriteCmp)
      (by simp [prefixDataMod]))).withCost_mono fun _ _ => by wr_omega
  have hadh := tdAdhesion_meets_unif (ws := ws) hpd
  have hm := tdRecomputeStats_meets (Tget := 30 * 1) (Twcmp := 20 * 1)
    (Tadh := fun B => kTdAdh * (B + 1))
    (hpd "tdRecomputeStats" (fun i => tdRecomputeStats (i "tdGetOrZero") (i "tdAdhesion")
      (i "tdWriteCmp")) (by simp [prefixDataMod]))
    hget hadh hwcmp
  exact hm.withCost_mono fun d _ => by dsimp only [kTdStats, kTdAdh]; wr_omega

private theorem tdRecomputeNode_meets_unif_aux {Q : Type*} {ws : ℕ} {prog : Program}
    {f statsP eval0P eval1P eval2P adhP evalP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {TevalCost : TDAutEvalIn Q → ℕ} {K1 K2 K3 : ℕ}
    (hp : prog.procs[f]? = some (tdRecomputeNode statsP eval0P eval1P eval2P))
    (hp0 : prog.procs[eval0P]? = some (tdEvalLeaf evalP))
    (hp1 : prog.procs[eval1P]? = some (tdEvalUnary adhP evalP))
    (hp2 : prog.procs[eval2P]? = some (tdEvalBinary adhP evalP))
    (hK1 : Meets ws prog statsP ((tdRecomputeStatsSpec ws).withCost fun d _ => K1 * (d.B + 1)))
    (hK2 : Meets ws prog adhP ((tdAdhesionSpec ws).withCost
      fun (_, B, _, _, _, _, _, _) _ => K2 * (B + 1)))
    (hK3 : Meets ws prog evalP ((tdAutEvalSpec ws A StateRep CtxOk ExtraPre).withCost
      fun d _ => K3 * TevalCost d)) :
    Meets ws prog f ((tdRecomputeNodeSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      (K1 + 2 * K2 + K3 + 220) * (TevalCost d.toEvalIn + d.ell + 2)) := by
  have h0 := tdEvalLeaf_meets (Teval := fun d => K3 * TevalCost d) hp0 hK3
  have h1 := tdEvalUnary_meets (Tadh := fun B => K2 * (B + 1))
    (Teval := fun d => K3 * TevalCost d) hp1 hK2 hK3
  have h2 := tdEvalBinary_meets (Tadh := fun B => K2 * (B + 1))
    (Teval := fun d => K3 * TevalCost d) hp2 hK2 hK3
  have hm := tdRecomputeNode_meets
    (Tstats := fun B => K1 * (B + 1))
    (Tadh := fun B => K2 * (B + 1))
    (Teval := fun d => K3 * TevalCost d)
    hp hK1 h0 h1 h2
  refine hm.withCost_mono fun d _ => ?_
  have ha : K1 * (d.ell + 1 + 1) ≤ K1 * (TevalCost d.toEvalIn + d.ell + 2) :=
    Nat.mul_le_mul_left K1 (by wr_omega)
  have hb : 2 * (K2 * (d.ell + 1 + 1)) ≤ 2 * K2 * (TevalCost d.toEvalIn + d.ell + 2) := by
    have := Nat.mul_le_mul_left (2 * K2)
      (show d.ell + 1 + 1 ≤ TevalCost d.toEvalIn + d.ell + 2 by wr_omega)
    have heq : 2 * (K2 * (d.ell + 1 + 1)) = 2 * K2 * (d.ell + 1 + 1) := by ring
    wr_omega
  have hc : K3 * TevalCost d.toEvalIn ≤ K3 * (TevalCost d.toEvalIn + d.ell + 2) :=
    Nat.mul_le_mul_left K3 (by wr_omega)
  have hd : 220 ≤ 220 * (TevalCost d.toEvalIn + d.ell + 2) := by wr_omega
  have hsum : (K1 + 2 * K2 + K3 + 220) * (TevalCost d.toEvalIn + d.ell + 2) =
      K1 * (TevalCost d.toEvalIn + d.ell + 2) + 2 * K2 * (TevalCost d.toEvalIn + d.ell + 2) +
      K3 * (TevalCost d.toEvalIn + d.ell + 2) + 220 * (TevalCost d.toEvalIn + d.ell + 2) := by
    ring
  wr_omega

private theorem tdRebuildBottomUp_meets_unif_aux {Q : Type*} {ws : ℕ} {prog : Program}
    {f recompP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop} {C : ℕ → ℕ} {K : ℕ} (hC : ∀ ell, 1 ≤ C ell)
    (hp : prog.procs[f]? = some (tdRebuildBottomUp recompP))
    (hrecomp : Meets ws prog recompP ((tdRecomputeNodeSpec ws A StateRep CtxOk ExtraPre).withCost
      fun d _ => K * C d.ell)) :
    Meets ws prog f ((tdRebuildBottomUpSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      (K + 50) * (d.order.length * C d.ell + 1)) := by
  have hreb := tdRebuildBottomUp_meets (Tnode := fun d => K * C d.ell)
    (Tmax := fun d => K * C d.ell) hp hrecomp (fun _ _ _ => le_rfl)
  refine hreb.withCost_mono fun d _ => ?_
  have h1 : K * C d.ell + 50 ≤ (K + 50) * C d.ell := by
    have := hC d.ell
    wr_nlinarith
  have h2 : d.order.length * (K * C d.ell + 50) ≤ d.order.length * ((K + 50) * C d.ell) :=
    Nat.mul_le_mul_left _ h1
  wr_nlinarith

/-- Uniform-constant verification of closure `"tdRebuildBottomUp"`. -/
theorem clRebuildBottomUp_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hclC : clCoreMod.Placed prog idx) (hclT : clTorsoMod.Placed prog idx)
    (hclA : clAutMod.Placed prog idx) (hclW : clAutWrapMod.Placed prog idx)
    (hpd : (prefixDataMod "clAutEvalWrap").Placed prog idx)
    (hpr : (prefixDriverMod "tdRecomputeNode").Placed prog idx)
    (c : ℕ) :
    Meets ws prog (idx "tdRebuildBottomUp")
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
        (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
        kClRebuild * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1)) := by
  have hstats := tdRecomputeStats_meets_unif (ws := ws) hpd
  have hadh := tdAdhesion_meets_unif (ws := ws) hpd
  have hwrap := clAutEvalWrap_meets_unif (ws := ws) ha ht hclC hclT hclA hclW c
  have hnode := tdRecomputeNode_meets_unif_aux (TevalCost := fun d => clEvalCost c d.ell)
    (hpd "tdRecomputeNode" (fun i => tdRecomputeNode (i "tdRecomputeStats") (i "tdEvalLeaf")
      (i "tdEvalUnary") (i "tdEvalBinary")) (by simp [prefixDataMod]))
    (hpd "tdEvalLeaf" (fun i => tdEvalLeaf (i "clAutEvalWrap")) (by simp [prefixDataMod]))
    (hpd "tdEvalUnary" (fun i => tdEvalUnary (i "tdAdhesion") (i "clAutEvalWrap"))
      (by simp [prefixDataMod]))
    (hpd "tdEvalBinary" (fun i => tdEvalBinary (i "tdAdhesion") (i "clAutEvalWrap"))
      (by simp [prefixDataMod]))
    hstats hadh hwrap
  exact tdRebuildBottomUp_meets_unif_aux (C := fun ell => clEvalCost c ell + ell + 2)
    (fun _ => by wr_omega)
    (hpr "tdRebuildBottomUp" (fun i => tdRebuildBottomUp (i "tdRecomputeNode"))
      (by simp [prefixDriverMod]))
    hnode

/-- Uniform-constant verification of witness `"witTdRebuildBottomUp"`. -/
theorem witRebuildBottomUp_meets_unif {ws : ℕ} {evalName : String} {prog : Program}
    {idx : String → ℕ}
    (hpd : (prefixDataMod evalName).Placed prog idx)
    (hwa : witnessAutMod.Placed prog idx)
    (hwe : witnessEvalMod.Placed prog idx)
    (hwp : witPrefixMod.Placed prog idx)
    (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    Meets ws prog (idx "witTdRebuildBottomUp")
      ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
        (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
        (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
        kWitRebuild * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1)) := by
  have hstats := tdRecomputeStats_meets_unif (ws := ws) hpd
  have hadh := tdAdhesion_meets_unif (ws := ws) hpd
  have heval := witEval_meets_unif (ws := ws) hwa hwe ℓ₀ numColors n vcol A
  have hnode := tdRecomputeNode_meets_unif_aux (TevalCost := fun _ => witEvalCost ℓ₀ A.numStates)
    (hwp "witRecomputeNode" (fun i => tdRecomputeNode (i "tdRecomputeStats")
      (i "witEvalLeaf") (i "witEvalUnary") (i "witEvalBinary")) (by simp [witPrefixMod]))
    (hwp "witEvalLeaf" (fun i => tdEvalLeaf (i "witEval")) (by simp [witPrefixMod]))
    (hwp "witEvalUnary" (fun i => tdEvalUnary (i "tdAdhesion") (i "witEval"))
      (by simp [witPrefixMod]))
    (hwp "witEvalBinary" (fun i => tdEvalBinary (i "tdAdhesion") (i "witEval"))
      (by simp [witPrefixMod]))
    hstats hadh heval
  exact tdRebuildBottomUp_meets_unif_aux (C := fun ell => witEvalCost ℓ₀ A.numStates + ell + 2)
    (fun _ => by wr_omega)
    (hwp "witTdRebuildBottomUp" (fun i => tdRebuildBottomUp (i "witRecomputeNode"))
      (by simp [witPrefixMod]))
    hnode

end RebuildUnif

/-! ## Section 3: Uniform Constants for Witness Extract and Dynamic TD Path/Edge Helpers -/

section OpsLeafUnif

/-- Uniform-constant verification of `"witExtract"` in `witnessAutMod` (constant `60`). -/
theorem witExtract_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (hwa : witnessAutMod.Placed prog idx) :
    Meets ws prog (idx "witExtract")
      ((witExtractSpec ws).withCost fun (_, _, accL) _ => 60 * (accL.length + 1)) :=
  (witExtract_meets (hwa "witExtract" (fun _ => witExtract)
    (by simp [witnessAutMod]))).withCost_mono fun (_, _, accL) _ => by dsimp only; wr_omega

/-- Uniform-constant verification of `"tdFlipVertexColor"` in `dynTDMod` (constant `30`). -/
theorem tdFlipVertexColor_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (htd : dynTDMod.Placed prog idx) :
    Meets ws prog (idx "tdFlipVertexColor")
      ((tdFlipVertexColorSpec ws).withCost fun _ _ => 30) :=
  tdFlipVertexColor_meets (htd "tdFlipVertexColor" (fun _ => tdFlipVertexColor)
    (by simp [dynTDMod]))

/-- Uniform-constant verification of `"tdPathToRootH"` (constant `70`). -/
theorem tdPathToRootH_meets_unif {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdPathToRootH) :
    Meets ws prog f ((tdPathToRootHSpec ws).withCost fun d _ => 70 * (d.fuel + 1)) :=
  (tdPathToRootH_meets hp).withCost_mono fun d _ => by wr_omega

/-- Uniform-constant verification of `"dynClearEdgeH"` (constant `180`). -/
theorem dynClearEdgeH_meets_unif {ws : ℕ} {prog : Program} {f : ℕ} {idx : String → ℕ}
    (hp : prog.procs[f]? = some (dynClearEdgeH (idx "clIdxOf")))
    (hc : clCoreMod.Placed prog idx) :
    Meets ws prog f ((dynClearEdgeHSpec ws).withCost fun d _ => 180 * (d.B + 1)) := by
  have hidx : Meets ws prog (idx "clIdxOf")
      ((clIdxOfSpec ws).withCost fun (xs, _) _ => 30 * (xs.length + 1)) :=
    (clIdxOf_meets (hc "clIdxOf" (fun _ => clIdxOf) (by simp [clCoreMod]))).withCost_mono
      fun (xs, _) _ => by dsimp only; wr_omega
  have hm := dynClearEdgeH_meets (Tidx := fun l => 30 * (l + 1)) hp hidx
    (fun _ _ h => Nat.mul_le_mul_left 30 (by wr_omega))
  exact hm.withCost_mono fun d _ => by wr_omega

end OpsLeafUnif

end MinorDecomp.Dyn
