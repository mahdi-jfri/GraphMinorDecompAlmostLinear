module

public import MinorDecomp.Dyn.WramClosureTorso

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Uniform-Constant Closure Core and Torso Verification (`WramDynOpsUnifCl1`)

Lifts the per-procedure `*_meets` theorems of `clCoreMod` (`WramClosureCore.lean`) and
`clTorsoMod` (`WramClosureTorso.lean`) to explicit, program-independent multiplicative constants
(quantified outside `ws, prog, idx`), as required by `DynOpsFacts` (`DynMSO2Main.lean`).

Exports `kClIdxOf`, `kClSortedDiff`, `kClSortedUnion2`, `kClListLexLe`, `kClCandLe`,
`kClFixBndIso`, `kClFillCombAdj`, `kClFwAll`, `kClExtractTorso`, `kClCandInsert`,
`fill_meets_unif`, `copy_meets_unif`, `odoNext_meets_unif`, `clCoreMod_meets_unif`, and
`clTorsoMod_meets_unif`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD

/-! ## Section 1: Uniform Leaf Constants (`fill`, `copy`, `odoNext`) -/

section LeafUnif

/-- Uniform multiplicative constant for `fill` (`14 * n + 10 ≤ 17 * (n + 1)`). -/
def kUnifFill : ℕ := 17

/-- Uniform multiplicative constant for `copy` (`17 * n + 10 ≤ 17 * (n + 1)`). -/
def kUnifCopy : ℕ := 17

/-- Uniform multiplicative constant for `odoNext` (`28 * n + 14 ≤ 28 * (n + 1)`). -/
def kUnifOdo : ℕ := 28

theorem fill_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) :
    Meets ws prog (idx "fill")
      ((fillSpec ws).withCost fun x _ => kUnifFill * (x.1.length + 1)) :=
  (fill_meets (ha "fill" (fun _ => WordRAM.Std.fill) (by first | mem_step | simp [arrayMod]))).withCost_mono
    fun x _ => by dsimp only [kUnifFill]; wr_omega

theorem copy_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) :
    Meets ws prog (idx "copy")
      ((copySpec ws).withCost fun x _ => kUnifCopy * (x.1.length + 1)) :=
  (copy_meets (ha "copy" (fun _ => WordRAM.Std.copy) (by first | mem_step | simp [arrayMod]))).withCost_mono
    fun x _ => by dsimp only [kUnifCopy]; wr_omega

theorem odoNext_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ht : typSeqMod.Placed prog idx) :
    Meets ws prog (idx "odoNext")
      ((odoNextSpec ws).withCost fun x _ => kUnifOdo * (x.1.length + 1)) :=
  (odoNext_meets (ht "odoNext" (fun _ => odoNext) (by first | mem_step | simp [typSeqMod]))).withCost_mono
    fun x _ => by dsimp only [kUnifOdo]; wr_omega

end LeafUnif

/-! ## Section 2: Uniform Constants for `clCoreMod` -/

section ClCoreUnif

/-- Uniform multiplicative constant for `clIdxOf`. -/
def kClIdxOf : ℕ := 30
/-- Uniform multiplicative constant for `clSortedDiff`. -/
def kClSortedDiff : ℕ := kClIdxOf + 100
/-- Uniform multiplicative constant for `clSortedUnion2`. -/
def kClSortedUnion2 : ℕ := 90
/-- Uniform multiplicative constant for `clListLexLe`. -/
def kClListLexLe : ℕ := 55
/-- Uniform multiplicative constant for `clCandLe`. -/
def kClCandLe : ℕ := 2 * kClSortedDiff + 2 * kClListLexLe + 90
/-- Uniform multiplicative constant for `clBuildPos`. -/
def kClBuildPos : ℕ := kClIdxOf + 110
/-- Uniform multiplicative constant for `clCheckNodup`. -/
def kClCheckNodup : ℕ := 2 * kClIdxOf + 85
/-- Uniform multiplicative constant for `clCheckIsoRow`. -/
def kClCheckIsoRow : ℕ := 80
/-- Uniform multiplicative constant for `clCheckIsoPerm`. -/
def kClCheckIsoPerm : ℕ := kClCheckNodup + 2 * kClCheckIsoRow + 150
/-- Uniform multiplicative constant for `clFixBndIso`. -/
def kClFixBndIso : ℕ :=
  2 * kUnifFill + 2 * kClSortedDiff + 2 * kClBuildPos + kClCheckIsoPerm + kUnifOdo + 260

private theorem clIdxOf_meets_const {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clIdxOf) :
    Meets ws prog f ((clIdxOfSpec ws).withCost fun (xs, _) _ => 30 * (xs.length + 1)) :=
  (clIdxOf_meets hp).withCost_mono fun (xs, _) _ => by dsimp only; wr_omega

private theorem clSortedDiff_meets_const {ws : ℕ} {prog : Program} {f idxOfP K : ℕ}
    (hp : prog.procs[f]? = some (clSortedDiff idxOfP))
    (hK : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => K * (xs.length + 1))) :
    Meets ws prog f
      ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ =>
        (K + 100) * (as.length * (bs.length + 1) + 1)) := by
  have hm := clSortedDiff_meets (Tidx := fun n => K * (n + 1)) hp hK
  refine hm.withCost_mono fun (as, bs, _) _ => ?_
  dsimp only
  have h1 : as.length * (K * (bs.length + 1) + 60) ≤ (K + 60) * (as.length * (bs.length + 1)) := by
    have : (K + 60) * (as.length * (bs.length + 1)) =
        as.length * (K * (bs.length + 1) + 60 * (bs.length + 1)) := by ring
    have := Nat.mul_le_mul_left as.length
      (show K * (bs.length + 1) + 60 ≤ K * (bs.length + 1) + 60 * (bs.length + 1) by wr_omega)
    wr_omega
  have h2 : (K + 100) * (as.length * (bs.length + 1) + 1) =
      (K + 60) * (as.length * (bs.length + 1)) +
      40 * (as.length * (bs.length + 1)) + (K + 100) := by ring
  wr_omega

private theorem clSortedUnion2_meets_const {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clSortedUnion2) :
    Meets ws prog f
      ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ => 90 * (as.length + bs.length + 1)) :=
  (clSortedUnion2_meets hp).withCost_mono fun (as, bs, _) _ => by dsimp only; wr_omega

private theorem clListLexLe_meets_const {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clListLexLe) :
    Meets ws prog f
      ((clListLexLeSpec ws).withCost fun (as, bs) _ => 55 * (as.length + bs.length + 1)) :=
  (clListLexLe_meets hp).withCost_mono fun (as, bs) _ => by
    dsimp only
    have : min as.length bs.length ≤ as.length + bs.length :=
      le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    wr_omega

private theorem clCandLe_meets_const {ws : ℕ} {prog : Program} {f diffP lexP K1 K2 : ℕ}
    (hp : prog.procs[f]? = some (clCandLe diffP lexP))
    (hK1 : Meets ws prog diffP
      ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => K1 * (as.length * (bs.length + 1) + 1)))
    (hK2 : Meets ws prog lexP
      ((clListLexLeSpec ws).withCost fun (as, bs) _ => K2 * (as.length + bs.length + 1))) :
    Meets ws prog f
      ((clCandLeSpec ws).withCost fun (c, ell, X, _, _) _ =>
        (2 * K1 + 2 * K2 + 90) * (clMaxVerts c ell * (X.card + 1) + 1)) := by
  have hm := clCandLe_meets
    (Tdiff := fun a b => K1 * (a * (b + 1) + 1))
    (Tlex := fun a b => K2 * (a + b + 1))
    hp hK1 hK2
    (fun a1 a2 b h => Nat.mul_le_mul_left K1 (by have := Nat.mul_le_mul_right (b + 1) h; wr_omega))
    (fun a1 a2 b1 b2 h1 h2 => Nat.mul_le_mul_left K2 (by wr_omega))
  refine hm.withCost_mono fun (c, ell, X, _, _) _ => ?_
  dsimp only
  wr_set M := clMaxVerts c ell
  have hM_le : M ≤ M * (X.card + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos _)
  have hK2' : K2 * (M + M + 1) ≤ 2 * K2 * (M * (X.card + 1) + 1) := by
    have : M + M + 1 ≤ 2 * (M * (X.card + 1) + 1) := by wr_omega
    calc K2 * (M + M + 1) ≤ K2 * (2 * (M * (X.card + 1) + 1)) := Nat.mul_le_mul_left K2 this
      _ = 2 * K2 * (M * (X.card + 1) + 1) := by ring
  have htot : (2 * K1 + 2 * K2 + 90) * (M * (X.card + 1) + 1) =
      2 * (K1 * (M * (X.card + 1) + 1)) + 2 * K2 * (M * (X.card + 1) + 1) +
      90 * (M * (X.card + 1) + 1) := by ring
  wr_omega

private theorem clBuildPos_meets_const {ws : ℕ} {prog : Program} {f idxOfP K : ℕ}
    (hp : prog.procs[f]? = some (clBuildPos idxOfP))
    (hK : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => K * (as.length + 1))) :
    Meets ws prog f
      ((clBuildPosSpec ws).withCost fun (vs, xs, ys) _ =>
        (K + 110) * ((xs.length + ys.length) * (vs.length + 1) + 1)) := by
  have hm := clBuildPos_meets (Tidx := fun n => K * (n + 1)) hp hK
  refine hm.withCost_mono fun (vs, xs, ys) _ => ?_
  dsimp only
  have h1 : (xs.length + ys.length) * (K * (vs.length + 1) + 65) ≤
      (K + 65) * ((xs.length + ys.length) * (vs.length + 1)) := by
    have : (K + 65) * ((xs.length + ys.length) * (vs.length + 1)) =
        (xs.length + ys.length) * (K * (vs.length + 1) + 65 * (vs.length + 1)) := by ring
    have := Nat.mul_le_mul_left (xs.length + ys.length)
      (show K * (vs.length + 1) + 65 ≤ K * (vs.length + 1) + 65 * (vs.length + 1) by wr_omega)
    wr_omega
  have h2 : (K + 110) * ((xs.length + ys.length) * (vs.length + 1) + 1) =
      (K + 65) * ((xs.length + ys.length) * (vs.length + 1)) +
      45 * ((xs.length + ys.length) * (vs.length + 1)) + (K + 110) := by ring
  wr_omega

private theorem clCheckNodup_meets_const {ws : ℕ} {prog : Program} {f idxOfP K : ℕ}
    (hp : prog.procs[f]? = some (clCheckNodup idxOfP))
    (hK : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => K * (as.length + 1))) :
    Meets ws prog f
      ((clCheckNodupSpec ws).withCost fun xs _ => (2 * K + 85) * (xs.length * xs.length + 1)) := by
  have hm := clCheckNodup_meets (Tidx := fun n => K * (n + 1)) hp hK
    (fun _ _ h => Nat.mul_le_mul_left K (by wr_omega))
  refine hm.withCost_mono fun xs _ => ?_
  have h1 : xs.length * (K * (xs.length + 1) + 50) ≤ (2 * K + 50) * (xs.length * xs.length + 1) := by
    cases hxs : xs.length with
    | zero => simp
    | succ m =>
      have hK' : K * (m + 1 + 1) + 50 ≤ (2 * K + 50) * (m + 1) := by
        have h1 : K * (m + 1 + 1) = K * (m + 1) + K := by ring
        have h2 : (2 * K + 50) * (m + 1) = K * (m + 1) + K * (m + 1) + 50 * (m + 1) := by ring
        have h3 : K ≤ K * (m + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos m)
        wr_omega
      have hmul := Nat.mul_le_mul_left (m + 1) hK'
      have h2 : (m + 1) * ((2 * K + 50) * (m + 1)) = (2 * K + 50) * ((m + 1) * (m + 1)) := by ring
      have h3 : (2 * K + 50) * ((m + 1) * (m + 1)) ≤ (2 * K + 50) * ((m + 1) * (m + 1) + 1) :=
        Nat.mul_le_mul_left _ (by wr_omega)
      wr_omega
  have h2 : (2 * K + 85) * (xs.length * xs.length + 1) =
      (2 * K + 50) * (xs.length * xs.length + 1) + 35 * (xs.length * xs.length + 1) := by ring
  wr_omega

private theorem clCheckIsoRow_meets_const {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clCheckIsoRow) :
    Meets ws prog f
      ((clCheckIsoRowSpec ws).withCost fun (_, _, _, H1, _, _, _) _ => 80 * (H1.verts.card + 1)) :=
  (clCheckIsoRow_meets hp).withCost_mono fun (_, _, _, H1, _, _, _) _ => by dsimp only; wr_omega

private theorem clCheckIsoPerm_meets_const {ws : ℕ} {prog : Program} {f nodupP rowP K1 K2 : ℕ}
    (hp : prog.procs[f]? = some (clCheckIsoPerm nodupP rowP))
    (hK1 : Meets ws prog nodupP
      ((clCheckNodupSpec ws).withCost fun xs _ => K1 * (xs.length * xs.length + 1)))
    (hK2 : Meets ws prog rowP
      ((clCheckIsoRowSpec ws).withCost fun (_, _, _, H1, _, _, _) _ => K2 * (H1.verts.card + 1))) :
    Meets ws prog f
      ((clCheckIsoPermSpec ws).withCost fun (_, _, _, H1, _, _) _ =>
        (K1 + 2 * K2 + 150) * (H1.verts.card * H1.verts.card + 1)) := by
  have hm := clCheckIsoPerm_meets
    (Tnd := fun n => K1 * (n * n + 1)) (Trow := fun n => K2 * (n + 1)) hp hK1 hK2
  refine hm.withCost_mono fun (_, _, X, H1, _, _) _ => ?_
  dsimp only
  have hsd_le : (H1.verts \ X).card ≤ H1.verts.card := Finset.card_le_card Finset.sdiff_subset
  have hsq_le : (H1.verts \ X).card * (H1.verts \ X).card ≤ H1.verts.card * H1.verts.card :=
    Nat.mul_le_mul hsd_le hsd_le
  have hK1' : K1 * ((H1.verts \ X).card * (H1.verts \ X).card + 1) ≤
      K1 * (H1.verts.card * H1.verts.card + 1) :=
    Nat.mul_le_mul_left K1 (by wr_omega)
  have hK2' : H1.verts.card * (K2 * (H1.verts.card + 1) + 90) ≤
      (2 * K2 + 90) * (H1.verts.card * H1.verts.card + 1) := by
    cases hk : H1.verts.card with
    | zero => simp
    | succ m =>
      have h1 : K2 * (m + 1 + 1) + 90 ≤ (2 * K2 + 90) * (m + 1) := by
        have ha : K2 * (m + 1 + 1) = K2 * (m + 1) + K2 := by ring
        have hb : (2 * K2 + 90) * (m + 1) = K2 * (m + 1) + K2 * (m + 1) + 90 * (m + 1) := by ring
        have hc : K2 ≤ K2 * (m + 1) := Nat.le_mul_of_pos_right K2 (Nat.succ_pos m)
        wr_omega
      have h2 := Nat.mul_le_mul_left (m + 1) h1
      have h3 : (m + 1) * ((2 * K2 + 90) * (m + 1)) = (2 * K2 + 90) * ((m + 1) * (m + 1)) := by ring
      have h4 : (2 * K2 + 90) * ((m + 1) * (m + 1)) ≤ (2 * K2 + 90) * ((m + 1) * (m + 1) + 1) :=
        Nat.mul_le_mul_left _ (by wr_omega)
      wr_omega
  have htot : (K1 + 2 * K2 + 150) * (H1.verts.card * H1.verts.card + 1) =
      K1 * (H1.verts.card * H1.verts.card + 1) +
      (2 * K2 + 90) * (H1.verts.card * H1.verts.card + 1) +
      60 * (H1.verts.card * H1.verts.card + 1) := by ring
  wr_omega

private theorem clFixBndIso_meets_const {ws : ℕ} {prog : Program}
    {f fillP diffP buildPosP checkPermP odoP K1 K2 K3 K4 K5 : ℕ}
    (hp : prog.procs[f]? = some (clFixBndIso fillP diffP buildPosP checkPermP odoP))
    (hK1 : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)))
    (hK2 : Meets ws prog diffP
      ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => K2 * (as.length * (bs.length + 1) + 1)))
    (hK3 : Meets ws prog buildPosP
      ((clBuildPosSpec ws).withCost fun (vs, xs, ys) _ =>
        K3 * ((xs.length + ys.length) * (vs.length + 1) + 1)))
    (hK4 : Meets ws prog checkPermP
      ((clCheckIsoPermSpec ws).withCost fun (_, _, _, H1, _, _) _ =>
        K4 * (H1.verts.card * H1.verts.card + 1)))
    (hK5 : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => K5 * (x.1.length + 1))) :
    Meets ws prog f
      ((clFixBndIsoSpec ws).withCost fun (c, ell, X, _, _) _ =>
        (2 * K1 + 2 * K2 + 2 * K3 + K4 + K5 + 260) * clFixBndIsoCost c ell X.card) := by
  have hm := clFixBndIso_meets
    (Tfill := fun n => K1 * (n + 1))
    (Tdiff := fun a b => K2 * (a * (b + 1) + 1))
    (Tbp := fun a b => K3 * (b * (a + 1) + 1))
    (Tcp := fun n => K4 * (n * n + 1))
    (Todo := fun n => K5 * (n + 1))
    hp hK1 hK2 hK3 hK4 hK5
    (fun _ _ h => Nat.mul_le_mul_left K1 (by wr_omega))
    (fun _ _ b h => Nat.mul_le_mul_left K2 (by have := Nat.mul_le_mul_right (b + 1) h; wr_omega))
    (fun a1 a2 _ _ h1 h2 => Nat.mul_le_mul_left K3
      (by have := Nat.mul_le_mul h2 (show a1 + 1 ≤ a2 + 1 by wr_omega); wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left K4 (by have := Nat.mul_le_mul h h; wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left K5 (by wr_omega))
  refine hm.withCost_mono fun (c, ell, X, _, _) _ => ?_
  dsimp only [clFixBndIsoCost]
  wr_set M := clMaxVerts c ell
  wr_set P := (c + 1) ^ c
  wr_set A := P * (M * M + 1)
  wr_set B := M * (M + X.card + 1) + 1
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hP_pos : 1 ≤ P := Nat.pow_pos (Nat.succ_pos c)
  have hA_ge : M * M + 1 ≤ A := Nat.le_mul_of_pos_left _ hP_pos
  have hdiff_le : M * (X.card + 1) + 1 ≤ B := by
    have : M * (X.card + 1) ≤ M * (M + X.card + 1) := Nat.mul_le_mul_left M (by wr_omega)
    wr_omega
  have hbp_le : M * (M + 1) + 1 ≤ B := by
    have : M * (M + 1) ≤ M * (M + X.card + 1) := Nat.mul_le_mul_left M (by wr_omega)
    wr_omega
  have hK1' : 2 * (K1 * (M + 1)) ≤ 2 * K1 * (A + B) := by
    have := Nat.mul_le_mul_left (2 * K1) (show M + 1 ≤ A + B by wr_omega)
    have h2 : 2 * (K1 * (M + 1)) = 2 * K1 * (M + 1) := by ring
    wr_omega
  have hK2' : 2 * (K2 * (M * (X.card + 1) + 1)) ≤ 2 * K2 * (A + B) := by
    have := Nat.mul_le_mul_left (2 * K2) (show M * (X.card + 1) + 1 ≤ A + B by wr_omega)
    have h2 : 2 * (K2 * (M * (X.card + 1) + 1)) = 2 * K2 * (M * (X.card + 1) + 1) := by ring
    wr_omega
  have hK3' : 2 * (K3 * (M * (M + 1) + 1)) ≤ 2 * K3 * (A + B) := by
    have := Nat.mul_le_mul_left (2 * K3) (show M * (M + 1) + 1 ≤ A + B by wr_omega)
    have h2 : 2 * (K3 * (M * (M + 1) + 1)) = 2 * K3 * (M * (M + 1) + 1) := by ring
    wr_omega
  have hstep : K4 * (M * M + 1) + K5 * (M + 1) + 80 ≤ (K4 + K5 + 80) * (M * M + 1) := by
    have c5 := Nat.mul_le_mul_left K5 (show M + 1 ≤ M * M + 1 by wr_omega)
    have c0 : 80 ≤ 80 * (M * M + 1) := by wr_omega
    have hsum : (K4 + K5 + 80) * (M * M + 1) =
        K4 * (M * M + 1) + K5 * (M * M + 1) + 80 * (M * M + 1) := by ring
    wr_omega
  have hPstep : P * (K4 * (M * M + 1) + K5 * (M + 1) + 80) ≤ (K4 + K5 + 80) * (A + B) := by
    calc P * _ ≤ P * ((K4 + K5 + 80) * (M * M + 1)) := Nat.mul_le_mul_left P hstep
      _ = (K4 + K5 + 80) * A := by ring
      _ ≤ (K4 + K5 + 80) * (A + B) := Nat.mul_le_mul_left _ (by wr_omega)
  have h180 : 180 ≤ 180 * (A + B) := by wr_omega
  have htot : (2 * K1 + 2 * K2 + 2 * K3 + K4 + K5 + 260) * (A + B) =
      2 * K1 * (A + B) + 2 * K2 * (A + B) + 2 * K3 * (A + B) +
      (K4 + K5 + 80) * (A + B) + 180 * (A + B) := by ring
  have hAB : P * (M * M + 1) + M * (M + X.card + 1) + 1 = A + B := by wr_omega
  rw [hAB]; wr_omega

/-- Uniform-constant verification of all exported `clCoreMod` procedures. -/
theorem clCoreMod_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hc : clCoreMod.Placed prog idx) :
    Meets ws prog (idx "clIdxOf")
      ((clIdxOfSpec ws).withCost fun (xs, _) _ => kClIdxOf * (xs.length + 1)) ∧
    Meets ws prog (idx "clSortedDiff")
      ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ =>
        kClSortedDiff * (as.length * (bs.length + 1) + 1)) ∧
    Meets ws prog (idx "clSortedUnion2")
      ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ =>
        kClSortedUnion2 * (as.length + bs.length + 1)) ∧
    Meets ws prog (idx "clListLexLe")
      ((clListLexLeSpec ws).withCost fun (as, bs) _ =>
        kClListLexLe * (as.length + bs.length + 1)) ∧
    Meets ws prog (idx "clCandLe")
      ((clCandLeSpec ws).withCost fun (c, ell, X, _, _) _ =>
        kClCandLe * (clMaxVerts c ell * (X.card + 1) + 1)) ∧
    Meets ws prog (idx "clFixBndIso")
      ((clFixBndIsoSpec ws).withCost fun (c, ell, X, _, _) _ =>
        kClFixBndIso * clFixBndIsoCost c ell X.card) := by
  have hfill := fill_meets_unif (ws := ws) ha
  have hodo := odoNext_meets_unif (ws := ws) ht
  have hidx := clIdxOf_meets_const (ws := ws) (hc "clIdxOf" (fun _ => clIdxOf) (by first | mem_step | simp [clCoreMod]))
  have hdiff := clSortedDiff_meets_const (ws := ws)
    (hc "clSortedDiff" (fun i => clSortedDiff (i "clIdxOf")) (by first | mem_step | simp [clCoreMod])) hidx
  have hunion := clSortedUnion2_meets_const (ws := ws)
    (hc "clSortedUnion2" (fun _ => clSortedUnion2) (by first | mem_step | simp [clCoreMod]))
  have hlex := clListLexLe_meets_const (ws := ws)
    (hc "clListLexLe" (fun _ => clListLexLe) (by first | mem_step | simp [clCoreMod]))
  have hcle := clCandLe_meets_const (ws := ws)
    (hc "clCandLe" (fun i => clCandLe (i "clSortedDiff") (i "clListLexLe")) (by first | mem_step | simp [clCoreMod]))
    hdiff hlex
  have hbp := clBuildPos_meets_const (ws := ws)
    (hc "clBuildPos" (fun i => clBuildPos (i "clIdxOf")) (by first | mem_step | simp [clCoreMod])) hidx
  have hnd := clCheckNodup_meets_const (ws := ws)
    (hc "clCheckNodup" (fun i => clCheckNodup (i "clIdxOf")) (by first | mem_step | simp [clCoreMod])) hidx
  have hrow := clCheckIsoRow_meets_const (ws := ws)
    (hc "clCheckIsoRow" (fun _ => clCheckIsoRow) (by first | mem_step | simp [clCoreMod]))
  have hcp := clCheckIsoPerm_meets_const (ws := ws)
    (hc "clCheckIsoPerm" (fun i => clCheckIsoPerm (i "clCheckNodup") (i "clCheckIsoRow"))
      (by first | mem_step | simp [clCoreMod]))
    hnd hrow
  have hiso := clFixBndIso_meets_const (ws := ws)
    (hc "clFixBndIso" (fun i => clFixBndIso (i "fill") (i "clSortedDiff") (i "clBuildPos")
      (i "clCheckIsoPerm") (i "odoNext")) (by first | mem_step | simp [clCoreMod]))
    hfill hdiff hbp hcp hodo
  exact ⟨hidx, hdiff, hunion, hlex, hcle, hiso⟩

end ClCoreUnif

/-! ## Section 3: Uniform Constants for `clTorsoMod` -/

section ClTorsoUnif

/-- Uniform multiplicative constant for `clAddGraphRow`. -/
def kClAddGraphRow : ℕ := kClIdxOf + 135
/-- Uniform multiplicative constant for `clAddGraphAdj`. -/
def kClAddGraphAdj : ℕ := kClAddGraphRow + 85
/-- Uniform multiplicative constant for `clFillCombAdj`. -/
def kClFillCombAdj : ℕ := kUnifFill + 3 * kClAddGraphAdj + 120
/-- Uniform multiplicative constant for `clFwRelaxRow`. -/
def kClFwRelaxRow : ℕ := 50
/-- Uniform multiplicative constant for `clFwRelaxStep`. -/
def kClFwRelaxStep : ℕ := kClFwRelaxRow + 80
/-- Uniform multiplicative constant for `clFwAll`. -/
def kClFwAll : ℕ := kClIdxOf + kClFwRelaxStep + 95
/-- Uniform multiplicative constant for `clExtractRow`. -/
def kClExtractRow : ℕ := kClIdxOf + 140
/-- Uniform multiplicative constant for `clExtractTorso`. -/
def kClExtractTorso : ℕ := kUnifCopy + 2 * kUnifFill + kClExtractRow + 170
/-- Uniform multiplicative constant for `clCandInsert`. -/
def kClCandInsert : ℕ := kClFixBndIso + kClCandLe + 4 * kUnifCopy + 150

private theorem clAddGraphRow_meets_const {ws : ℕ} {prog : Program} {f idxOfP K : ℕ}
    (hp : prog.procs[f]? = some (clAddGraphRow idxOfP))
    (hK : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => K * (as.length + 1))) :
    Meets ws prog f
      ((clAddGraphRowSpec ws).withCost fun (H, _, vList, _, _) _ =>
        (K + 135) * ((H.verts.card + 1) * (vList.length + 1))) := by
  have hm := clAddGraphRow_meets (Tidx := fun n => K * (n + 1)) hp hK
  refine hm.withCost_mono fun (H, _, vList, _, _) _ => ?_
  dsimp only
  have h1 : (H.verts.card + 1) * (K * (vList.length + 1) + 75) ≤
      (K + 75) * ((H.verts.card + 1) * (vList.length + 1)) := by
    have : (K + 75) * ((H.verts.card + 1) * (vList.length + 1)) =
        (H.verts.card + 1) * (K * (vList.length + 1) + 75 * (vList.length + 1)) := by ring
    have := Nat.mul_le_mul_left (H.verts.card + 1)
      (show K * (vList.length + 1) + 75 ≤ K * (vList.length + 1) + 75 * (vList.length + 1) by wr_omega)
    wr_omega
  have h2 : 60 ≤ 60 * ((H.verts.card + 1) * (vList.length + 1)) :=
    Nat.le_mul_of_pos_right 60 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have htot : (K + 135) * ((H.verts.card + 1) * (vList.length + 1)) =
      (K + 75) * ((H.verts.card + 1) * (vList.length + 1)) +
      60 * ((H.verts.card + 1) * (vList.length + 1)) := by ring
  wr_omega

private theorem clAddGraphAdj_meets_const {ws : ℕ} {prog : Program} {f addRowP K : ℕ}
    (hp : prog.procs[f]? = some (clAddGraphAdj addRowP))
    (hK : Meets ws prog addRowP
      ((clAddGraphRowSpec ws).withCost fun (H, _, vList, _, _) _ =>
        K * ((H.verts.card + 1) * (vList.length + 1)))) :
    Meets ws prog f
      ((clAddGraphAdjSpec ws).withCost fun (H, _, vList, _) _ =>
        (K + 85) * (H.verts.card * (H.verts.card + 1) * (vList.length + 1) + 1)) := by
  have hm := clAddGraphAdj_meets (Trow := fun k n => K * ((k + 1) * (n + 1))) hp hK
  refine hm.withCost_mono fun (H, _, vList, _) _ => ?_
  dsimp only
  wr_set k := H.verts.card
  wr_set n := vList.length
  have h1 : k * (K * ((k + 1) * (n + 1)) + 50) ≤ (K + 50) * (k * (k + 1) * (n + 1)) := by
    have : (K + 50) * (k * (k + 1) * (n + 1)) =
        k * (K * ((k + 1) * (n + 1)) + 50 * ((k + 1) * (n + 1))) := by ring
    have hge : 1 ≤ (k + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have := Nat.mul_le_mul_left k
      (show K * ((k + 1) * (n + 1)) + 50 ≤ K * ((k + 1) * (n + 1)) + 50 * ((k + 1) * (n + 1)) by wr_omega)
    wr_omega
  have htot : (K + 85) * (k * (k + 1) * (n + 1) + 1) =
      (K + 50) * (k * (k + 1) * (n + 1)) + 35 * (k * (k + 1) * (n + 1)) + (K + 85) := by ring
  wr_omega

private theorem clFillCombAdj_meets_const {ws : ℕ} {prog : Program} {f fillP addAdjP K1 K2 : ℕ}
    (hp : prog.procs[f]? = some (clFillCombAdj fillP addAdjP))
    (hK1 : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)))
    (hK2 : Meets ws prog addAdjP
      ((clAddGraphAdjSpec ws).withCost fun (H, _, vList, _) _ =>
        K2 * (H.verts.card * (H.verts.card + 1) * (vList.length + 1) + 1))) :
    Meets ws prog f
      ((clFillCombAdjSpec ws).withCost fun (_, _, _, M, vList) _ =>
        (K1 + 3 * K2 + 120) * (M * (M + 1) * (vList.length + 1) + vList.length * vList.length + 1)) := by
  have hm := clFillCombAdj_meets
    (Tfill := fun n => K1 * (n + 1))
    (Tadj := fun k n => K2 * (k * (k + 1) * (n + 1) + 1))
    hp hK1 hK2
    (fun k1 k2 n h => Nat.mul_le_mul_left K2 (by
      have h1 : k1 * (k1 + 1) ≤ k2 * (k2 + 1) := Nat.mul_le_mul h (by wr_omega)
      have h2 := Nat.mul_le_mul_right (n + 1) h1
      wr_omega))
  refine hm.withCost_mono fun (_, _, _, M, vList) _ => ?_
  dsimp only
  wr_set A := M * (M + 1) * (vList.length + 1)
  wr_set B := vList.length * vList.length
  have hK1' : K1 * (B + 1) ≤ K1 * (A + B + 1) := Nat.mul_le_mul_left K1 (by wr_omega)
  have hK2' : 3 * (K2 * (A + 1)) ≤ 3 * K2 * (A + B + 1) := by
    have : 3 * (K2 * (A + 1)) = 3 * K2 * (A + 1) := by ring
    have := Nat.mul_le_mul_left (3 * K2) (show A + 1 ≤ A + B + 1 by wr_omega)
    wr_omega
  have h120 : 120 ≤ 120 * (A + B + 1) := by wr_omega
  have htot : (K1 + 3 * K2 + 120) * (A + B + 1) =
      K1 * (A + B + 1) + 3 * K2 * (A + B + 1) + 120 * (A + B + 1) := by ring
  wr_omega

private theorem clFwRelaxRow_meets_const {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clFwRelaxRow) :
    Meets ws prog f ((clFwRelaxRowSpec ws).withCost fun (N, _, _, _) _ => 50 * (N + 1)) :=
  (clFwRelaxRow_meets hp).withCost_mono fun (N, _, _, _) _ => by dsimp only; wr_omega

private theorem clFwRelaxStep_meets_const {ws : ℕ} {prog : Program} {f relaxRowP K : ℕ}
    (hp : prog.procs[f]? = some (clFwRelaxStep relaxRowP))
    (hK : Meets ws prog relaxRowP ((clFwRelaxRowSpec ws).withCost fun (N, _, _, _) _ => K * (N + 1))) :
    Meets ws prog f
      ((clFwRelaxStepSpec ws).withCost fun (N, _, _) _ => (K + 80) * (N * (N + 1) + 1)) := by
  have hm := clFwRelaxStep_meets (Trow := fun n => K * (n + 1)) hp hK
  refine hm.withCost_mono fun (N, _, _) _ => ?_
  dsimp only
  have h1 : N * (K * (N + 1) + 45) ≤ (K + 45) * (N * (N + 1)) := by
    have : (K + 45) * (N * (N + 1)) = N * (K * (N + 1) + 45 * (N + 1)) := by ring
    have := Nat.mul_le_mul_left N (show K * (N + 1) + 45 ≤ K * (N + 1) + 45 * (N + 1) by wr_omega)
    wr_omega
  have htot : (K + 80) * (N * (N + 1) + 1) =
      (K + 45) * (N * (N + 1)) + 35 * (N * (N + 1)) + (K + 80) := by ring
  wr_omega

private theorem clFwAll_meets_const {ws : ℕ} {prog : Program} {f idxOfP relaxStepP K1 K2 : ℕ}
    (hp : prog.procs[f]? = some (clFwAll idxOfP relaxStepP))
    (hK1 : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => K1 * (as.length + 1)))
    (hK2 : Meets ws prog relaxStepP
      ((clFwRelaxStepSpec ws).withCost fun (N, _, _) _ => K2 * (N * (N + 1) + 1))) :
    Meets ws prog f
      ((clFwAllSpec ws).withCost fun (_, vList, A) _ =>
        (K1 + K2 + 95) * (vList.length * (vList.length * (vList.length + 1) + A.card + 1) + 1)) := by
  have hm := clFwAll_meets
    (Tidx := fun n => K1 * (n + 1))
    (Tstep := fun n => K2 * (n * (n + 1) + 1)) hp hK1 hK2
  refine hm.withCost_mono fun (_, vList, A) _ => ?_
  dsimp only
  wr_set N := vList.length
  wr_set S := N * (N + 1) + A.card + 1
  have h1 : K1 * (A.card + 1) + K2 * (N * (N + 1) + 1) + 60 ≤ (K1 + K2 + 60) * S := by
    have c1 : K1 * (A.card + 1) ≤ K1 * S := Nat.mul_le_mul_left K1 (by wr_omega)
    have c2 : K2 * (N * (N + 1) + 1) ≤ K2 * S := Nat.mul_le_mul_left K2 (by wr_omega)
    have c0 : 60 ≤ 60 * S := by wr_omega
    have hsum : (K1 + K2 + 60) * S = K1 * S + K2 * S + 60 * S := by ring
    wr_omega
  have hN := Nat.mul_le_mul_left N h1
  have hN' : N * ((K1 + K2 + 60) * S) = (K1 + K2 + 60) * (N * S) := by ring
  have htot : (K1 + K2 + 95) * (N * S + 1) =
      (K1 + K2 + 60) * (N * S) + 35 * (N * S) + (K1 + K2 + 95) := by ring
  wr_omega

private theorem clExtractRow_meets_const {ws : ℕ} {prog : Program} {f idxOfP K : ℕ}
    (hp : prog.procs[f]? = some (clExtractRow idxOfP))
    (hK : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => K * (as.length + 1))) :
    Meets ws prog f
      ((clExtractRowSpec ws).withCost fun (_, vList, A, _, _, _) _ =>
        (K + 140) * ((A.card + 1) * (vList.length + 1))) := by
  have hm := clExtractRow_meets (Tidx := fun n => K * (n + 1)) hp hK
  refine hm.withCost_mono fun (_, vList, A, _, _, _) _ => ?_
  dsimp only
  have h1 : (A.card + 1) * (K * (vList.length + 1) + 80) ≤
      (K + 80) * ((A.card + 1) * (vList.length + 1)) := by
    have : (K + 80) * ((A.card + 1) * (vList.length + 1)) =
        (A.card + 1) * (K * (vList.length + 1) + 80 * (vList.length + 1)) := by ring
    have := Nat.mul_le_mul_left (A.card + 1)
      (show K * (vList.length + 1) + 80 ≤ K * (vList.length + 1) + 80 * (vList.length + 1) by wr_omega)
    wr_omega
  have h2 : 60 ≤ 60 * ((A.card + 1) * (vList.length + 1)) :=
    Nat.le_mul_of_pos_right 60 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have htot : (K + 140) * ((A.card + 1) * (vList.length + 1)) =
      (K + 80) * ((A.card + 1) * (vList.length + 1)) +
      60 * ((A.card + 1) * (vList.length + 1)) := by ring
  wr_omega

private theorem clExtractTorso_meets_const {ws : ℕ} {prog : Program}
    {f copyP fillP extractRowP K1 K2 K3 : ℕ}
    (hp : prog.procs[f]? = some (clExtractTorso copyP fillP extractRowP))
    (hK1 : Meets ws prog copyP ((copySpec ws).withCost fun x _ => K1 * (x.1.length + 1)))
    (hK2 : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K2 * (x.1.length + 1)))
    (hK3 : Meets ws prog extractRowP
      ((clExtractRowSpec ws).withCost fun (_, vList, A, _, _, _) _ =>
        K3 * ((A.card + 1) * (vList.length + 1)))) :
    Meets ws prog f
      ((clExtractTorsoSpec ws).withCost fun (c, ell, _, vList, A, _) _ =>
        let M := clMaxVerts c ell
        (K1 + 2 * K2 + K3 + 170) * (A.card * (A.card + 1) * (vList.length + 1) + M * M + 1)) := by
  have hm := clExtractTorso_meets
    (Tcopy := fun n => K1 * (n + 1))
    (Tfill := fun n => K2 * (n + 1))
    (Trow := fun k n => K3 * ((k + 1) * (n + 1)))
    hp hK1 hK2 hK3
    (fun _ _ h => Nat.mul_le_mul_left K1 (by wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left K2 (by wr_omega))
  refine hm.withCost_mono fun (c, ell, _, vList, A, _) _ => ?_
  dsimp only
  wr_set M := clMaxVerts c ell
  wr_set S := A.card * (A.card + 1) * (vList.length + 1) + M * M + 1
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hK1' : K1 * (M + 1) ≤ K1 * S := Nat.mul_le_mul_left K1 (by wr_omega)
  have hK2a : K2 * (M + 1) ≤ K2 * S := Nat.mul_le_mul_left K2 (by wr_omega)
  have hK2b : K2 * (M * M + 1) ≤ K2 * S := Nat.mul_le_mul_left K2 (by wr_omega)
  have hK3' : A.card * (K3 * ((A.card + 1) * (vList.length + 1)) + 50) ≤ (K3 + 50) * S := by
    have h1 : A.card * (K3 * ((A.card + 1) * (vList.length + 1)) + 50) ≤
        (K3 + 50) * (A.card * (A.card + 1) * (vList.length + 1)) := by
      have : (K3 + 50) * (A.card * (A.card + 1) * (vList.length + 1)) =
          A.card * (K3 * ((A.card + 1) * (vList.length + 1)) + 50 * ((A.card + 1) * (vList.length + 1))) := by ring
      have hge : 1 ≤ (A.card + 1) * (vList.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have := Nat.mul_le_mul_left A.card
        (show K3 * ((A.card + 1) * (vList.length + 1)) + 50 ≤
          K3 * ((A.card + 1) * (vList.length + 1)) + 50 * ((A.card + 1) * (vList.length + 1)) by wr_omega)
      wr_omega
    exact le_trans h1 (Nat.mul_le_mul_left (K3 + 50) (by wr_omega))
  have h120 : 120 ≤ 120 * S := by wr_omega
  have htot : (K1 + 2 * K2 + K3 + 170) * S = K1 * S + K2 * S + K2 * S + (K3 + 50) * S + 120 * S := by ring
  wr_omega

private theorem clCandInsert_meets_const {ws : ℕ} {prog : Program}
    {f isoP candLeP copyP K1 K2 K3 : ℕ}
    (hp : prog.procs[f]? = some (clCandInsert isoP candLeP copyP))
    (hK1 : Meets ws prog isoP
      ((clFixBndIsoSpec ws).withCost fun (c, ell, X, _, _) _ => K1 * clFixBndIsoCost c ell X.card))
    (hK2 : Meets ws prog candLeP
      ((clCandLeSpec ws).withCost fun (c, ell, X, _, _) _ =>
        K2 * (clMaxVerts c ell * (X.card + 1) + 1)))
    (hK3 : Meets ws prog copyP ((copySpec ws).withCost fun x _ => K3 * (x.1.length + 1))) :
    Meets ws prog f
      ((clCandInsertSpec ws).withCost fun (c, ell, X, qs, _, _) _ =>
        (K1 + K2 + 4 * K3 + 150) * ((qs.length + 1) * clFixBndIsoCost c ell X.card)) := by
  have hm := clCandInsert_meets
    (Tiso := fun c ell lx => K1 * clFixBndIsoCost c ell lx)
    (Tcle := fun c ell lx => K2 * (clMaxVerts c ell * (lx + 1) + 1))
    (Tcopy := fun n => K3 * (n + 1))
    hp hK1 hK2 hK3
  refine hm.withCost_mono fun (c, ell, X, qs, _, _) _ => ?_
  dsimp only
  wr_set M := clMaxVerts c ell
  wr_set F := clFixBndIsoCost c ell X.card
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hP_pos : 1 ≤ (c + 1) ^ c := Nat.pow_pos (Nat.succ_pos c)
  have hM2_le_F : M * M + 1 ≤ F := by
    unfold F clFixBndIsoCost
    have : M * M + 1 ≤ (c + 1) ^ c * (M * M + 1) := Nat.le_mul_of_pos_left _ hP_pos
    dsimp only [M] at this ⊢; wr_omega
  have hcle_le_F : M * (X.card + 1) + 1 ≤ F := by
    unfold F clFixBndIsoCost
    have : M * (X.card + 1) ≤ M * (M + X.card + 1) := Nat.mul_le_mul_left M (by wr_omega)
    dsimp only [M] at this ⊢; wr_omega
  have hE_le_4F : clEntryWords c ell + 1 ≤ 4 * F := by
    unfold clEntryWords
    have : 2 + M + M * M + 1 ≤ 4 * (M * M + 1) := by wr_omega
    dsimp only [M] at this hM2_le_F ⊢; wr_omega
  have hF_pos : 1 ≤ F := by wr_omega
  have hqs_term : qs.length * (K1 * F + 60) ≤ (K1 + 60) * ((qs.length + 1) * F) := by
    have h1 : K1 * F + 60 ≤ (K1 + 60) * F := by
      have : (K1 + 60) * F = K1 * F + 60 * F := by ring
      wr_omega
    calc qs.length * (K1 * F + 60) ≤ qs.length * ((K1 + 60) * F) := Nat.mul_le_mul_left _ h1
      _ = (K1 + 60) * (qs.length * F) := by ring
      _ ≤ (K1 + 60) * ((qs.length + 1) * F) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right F (by wr_omega))
  have hK2' : K2 * (M * (X.card + 1) + 1) ≤ K2 * ((qs.length + 1) * F) := by
    calc K2 * (M * (X.card + 1) + 1) ≤ K2 * F := Nat.mul_le_mul_left K2 hcle_le_F
      _ ≤ K2 * ((qs.length + 1) * F) :=
        Nat.mul_le_mul_left K2 (Nat.le_mul_of_pos_left F (Nat.succ_pos _))
  have hK3' : K3 * (clEntryWords c ell + 1) ≤ 4 * K3 * ((qs.length + 1) * F) := by
    calc K3 * (clEntryWords c ell + 1) ≤ K3 * (4 * F) := Nat.mul_le_mul_left K3 hE_le_4F
      _ = 4 * K3 * F := by ring
      _ ≤ 4 * K3 * ((qs.length + 1) * F) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left F (Nat.succ_pos _))
  have h90 : 90 ≤ 90 * ((qs.length + 1) * F) :=
    Nat.le_mul_of_pos_right 90 (Nat.mul_pos (Nat.succ_pos _) hF_pos)
  have htot : (K1 + K2 + 4 * K3 + 150) * ((qs.length + 1) * F) =
      (K1 + 60) * ((qs.length + 1) * F) + K2 * ((qs.length + 1) * F) +
      4 * K3 * ((qs.length + 1) * F) + 90 * ((qs.length + 1) * F) := by ring
  wr_omega

/-- Uniform-constant verification of all exported `clTorsoMod` procedures. -/
theorem clTorsoMod_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hc : clCoreMod.Placed prog idx) (hto : clTorsoMod.Placed prog idx) :
    Meets ws prog (idx "clFillCombAdj")
      ((clFillCombAdjSpec ws).withCost fun (_, _, _, M, vList) _ =>
        kClFillCombAdj * (M * (M + 1) * (vList.length + 1) + vList.length * vList.length + 1)) ∧
    Meets ws prog (idx "clFwAll")
      ((clFwAllSpec ws).withCost fun (_, vList, A) _ =>
        kClFwAll * (vList.length * (vList.length * (vList.length + 1) + A.card + 1) + 1)) ∧
    Meets ws prog (idx "clExtractTorso")
      ((clExtractTorsoSpec ws).withCost fun (c, ell, _, vList, A, _) _ =>
        let M := clMaxVerts c ell
        kClExtractTorso * (A.card * (A.card + 1) * (vList.length + 1) + M * M + 1)) ∧
    Meets ws prog (idx "clCandInsert")
      ((clCandInsertSpec ws).withCost fun (c, ell, X, qs, _, _) _ =>
        kClCandInsert * ((qs.length + 1) * clFixBndIsoCost c ell X.card)) := by
  have hcopy := copy_meets_unif (ws := ws) ha
  have hfill := fill_meets_unif (ws := ws) ha
  have hcore := clCoreMod_meets_unif (ws := ws) ha ht hc
  have hidx := hcore.1
  have hcle := hcore.2.2.2.2.1
  have hiso := hcore.2.2.2.2.2
  have haddRow := clAddGraphRow_meets_const (ws := ws)
    (hto "clAddGraphRow" (fun i => clAddGraphRow (i "clIdxOf")) (by first | mem_step | simp [clTorsoMod])) hidx
  have haddAdj := clAddGraphAdj_meets_const (ws := ws)
    (hto "clAddGraphAdj" (fun i => clAddGraphAdj (i "clAddGraphRow")) (by first | mem_step | simp [clTorsoMod])) haddRow
  have hfillComb := clFillCombAdj_meets_const (ws := ws)
    (hto "clFillCombAdj" (fun i => clFillCombAdj (i "fill") (i "clAddGraphAdj"))
      (by first | mem_step | simp [clTorsoMod]))
    hfill haddAdj
  have hfwRow := clFwRelaxRow_meets_const (ws := ws)
    (hto "clFwRelaxRow" (fun _ => clFwRelaxRow) (by first | mem_step | simp [clTorsoMod]))
  have hfwStep := clFwRelaxStep_meets_const (ws := ws)
    (hto "clFwRelaxStep" (fun i => clFwRelaxStep (i "clFwRelaxRow")) (by first | mem_step | simp [clTorsoMod])) hfwRow
  have hfwAll := clFwAll_meets_const (ws := ws)
    (hto "clFwAll" (fun i => clFwAll (i "clIdxOf") (i "clFwRelaxStep")) (by first | mem_step | simp [clTorsoMod]))
    hidx hfwStep
  have hextRow := clExtractRow_meets_const (ws := ws)
    (hto "clExtractRow" (fun i => clExtractRow (i "clIdxOf")) (by first | mem_step | simp [clTorsoMod])) hidx
  have hextTorso := clExtractTorso_meets_const (ws := ws)
    (hto "clExtractTorso" (fun i => clExtractTorso (i "copy") (i "fill") (i "clExtractRow"))
      (by first | mem_step | simp [clTorsoMod]))
    hcopy hfill hextRow
  have hcandIns := clCandInsert_meets_const (ws := ws)
    (hto "clCandInsert" (fun i => clCandInsert (i "clFixBndIso") (i "clCandLe") (i "copy"))
      (by first | mem_step | simp [clTorsoMod]))
    hiso hcle hcopy
  exact ⟨hfillComb, hfwAll, hextTorso, hcandIns⟩

end ClTorsoUnif

end MinorDecomp.Dyn
