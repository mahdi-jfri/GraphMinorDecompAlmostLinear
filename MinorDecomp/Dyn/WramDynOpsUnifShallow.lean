module

public import MinorDecomp.Dyn.WramDynOpsUnifCl1
public import MinorDecomp.Dyn.WramLeanInit
public import MinorDecomp.Dyn.WramShallowDriver
public import MinorDecomp.Dyn.WramTDBinarize
public import MinorDecomp.Dyn.WramTDDecodeBags
public import MinorDecomp.Dyn.WramTDDecodeTree
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Bfs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Uniform-Constant Shallow-Decomposition Dependency Verification (`WramDynOpsUnifShallow`)

Lifts the dependency modules of `leanShallowMod` (`WramLeanShallow.lean`) to explicit,
program-independent multiplicative constants (quantified outside `ws, prog, idx`):

1. `adjBuild_meets_unif` (`120`) and `bfs_meets_unif` (`100`).
2. `tdDecodeBags_meets_unif` (`kTdDecodeBags`).
3. `tdBinarizeTree_meets_unif` (`kTdBinarizeTree`).
4. `rcShallowLoop_meets_unif` (`kRcShallowLoop`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD

section ShallowDepsUnif

/-- Uniform-constant verification of `"adjBuild"` in `adjMod`. -/
theorem adjBuild_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ ws)
    (ha : arrayMod.Placed prog idx) (hadj : adjMod.Placed prog idx) :
    Meets ws prog (idx "adjBuild")
      ((adjBuildSpec ws).withCost fun x _ => 120 * (x.1 + x.2.1.length + 1)) := by
  have hc := adjCount_meets hw
    (hadj "adjCount" (fun _ => adjCount) (by first | mem_step | simp [adjMod]))
  have hpre := prefixSums_meets (w := ws)
    (ha "prefixSums" (fun _ => WordRAM.Std.prefixSums) (by first | mem_step | simp [arrayMod]))
  have hfill := adjFill_meets hw
    (hadj "adjFill" (fun _ => adjFill) (by first | mem_step | simp [adjMod]))
  have hm := adjBuild_meets
    (hadj "adjBuild" (fun i => adjBuild (i "adjCount") (i "prefixSums") (i "adjFill"))
      (by first | mem_step | simp [adjMod]))
    hc hpre hfill
  exact hm.withCost_mono fun x _ => by simp only [adjBuildCost]; wr_omega

/-- Uniform-constant verification of `"bfs"` in `bfsMod`. -/
theorem bfs_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (hbfs : bfsMod.Placed prog idx) :
    Meets ws prog (idx "bfs")
      ((bfsSpec ws).withCost fun x _ => 100 * (x.1 + start x.2.1 x.1 + 1)) := by
  have hscan := bfsScan_meets (w := ws)
    (hbfs "bfsScan" (fun _ => bfsScan) (by first | mem_step | simp [bfsMod]))
  have hm := bfs_meets
    (hbfs "bfs" (fun i => bfs (i "bfsScan")) (by first | mem_step | simp [bfsMod]))
    hscan
  exact hm.withCost_mono fun x _ => by simp only [bfsCost]; wr_omega

/-- Uniform multiplicative constant for `tdDecodeBags`. -/
def kTdDecodeBags : ℕ := 110 + kUnifFill + 280
private def kTdBinAttachOne : ℕ := kUnifCopy + 120
/-- Uniform multiplicative constant for `tdBinarizeTree`. -/
def kTdBinarizeTree : ℕ := 65 + (kUnifCopy + 120) + 80 + 60
/-- Uniform multiplicative constant for `tdWidenBagRows`. -/
def kTdWidenBagRows : ℕ := kUnifCopy + 55

private def kTdSortedUnion3 : ℕ := 2 * 90 + 30
private def kRcPassCompress : ℕ := 30 + 90
private def kRcApplyRakeOne : ℕ := 3 * kTdSortedUnion3 + 3 * 40 + 180
private def kRcApplyCompOne : ℕ := 3 * kTdSortedUnion3 + 3 * 40 + kUnifCopy + 220
private def kRcApplyRakePass : ℕ := kRcApplyRakeOne + 100
private def kRcApplyCompPass : ℕ := kRcApplyCompOne + 100
private def kRcShallowRound : ℕ :=
  85 + kRcPassCompress + kRcApplyRakePass + kRcApplyCompPass + 80 + kUnifCopy + 120
/-- Uniform multiplicative constant for `rcShallowLoop`. -/
def kRcShallowLoop : ℕ :=
  6 * (2 * (85 + (30 + 90) + ((3 * (2 * 90 + 30) + 3 * 40 + 180) + 100) +
    ((3 * (2 * 90 + 30) + 3 * 40 + kUnifCopy + 220) + 100) + 80 + kUnifCopy + 120) + 40) + 40

/-- Uniform-constant verification of `"tdDecodeBags"` in `tdDecodeBagsMod`. -/
theorem tdDecodeBags_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (hd : tdDecodeBagsMod.Placed prog idx) :
    Meets ws prog (idx "tdDecodeBags")
      ((tdDecodeBagsSpec ws).withCost fun d _ =>
        kTdDecodeBags * ((encLists d.bags).length * (d.B0 + 1) + 1)) := by
  have hfill := fill_meets_unif (ws := ws) ha
  have hins := tdSortInsertDedup_meets (ws := ws)
    (hd "tdSortInsertDedup" (fun _ => tdSortInsertDedup) (by first | mem_step | simp [tdDecodeBagsMod]))
  have hone := tdDecodeOneBag_meets
    (hd "tdDecodeOneBag" (fun i => tdDecodeOneBag (i "tdSortInsertDedup") (i "fill"))
      (by first | mem_step | simp [tdDecodeBagsMod])) hins hfill
  have hdec := tdDecodeBags_meets
    (hd "tdDecodeBags" (fun i => tdDecodeBags (i "tdDecodeOneBag")) (by first | mem_step | simp [tdDecodeBagsMod]))
    hone
  refine hdec.withCost_mono fun d _ => ?_
  dsimp only [kTdDecodeBags]
  have h1 : 110 * d.B0 + kUnifFill * (d.B0 + 1) + 280 ≤
      (110 + kUnifFill + 280) * (d.B0 + 1) := by
    have : (110 + kUnifFill + 280) * (d.B0 + 1) =
        110 * d.B0 + 110 + kUnifFill * (d.B0 + 1) + 280 * d.B0 + 280 := by ring
    wr_omega
  have h2 := Nat.mul_le_mul_left (encLists d.bags).length h1
  have h3 : (110 + kUnifFill + 280) * ((encLists d.bags).length * (d.B0 + 1) + 1) =
      (encLists d.bags).length * ((110 + kUnifFill + 280) * (d.B0 + 1)) +
      (110 + kUnifFill + 280) := by ring
  wr_linarith

/-- Uniform-constant verification of `"tdBinarizeTree"` in `tdBinarizeMod`. -/
theorem tdBinarizeTree_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (hdt : tdDecodeTreeMod.Placed prog idx)
    (hbind : tdBinarizeMod.Placed prog idx) :
    Meets ws prog (idx "tdBinarizeTree")
      ((tdBinarizeTreeSpec ws).withCost fun d _ =>
        kTdBinarizeTree * (start d.G d.K * (d.B0 + 1) + d.K + 1)) := by
  have hcopy := copy_meets_unif (ws := ws) ha
  have hcnt : Meets ws prog (idx "tdCountChildren")
      ((tdCountChildrenSpec ws).withCost fun d _ => 65 * ((d.G d.u).length + 1)) :=
    (tdCountChildren_meets (hdt "tdCountChildren" (fun _ => tdCountChildren)
      (by first | mem_step | simp [tdDecodeTreeMod]))).withCost_mono fun d _ => by wr_omega
  have h1 : Meets ws prog (idx "tdBinAttachOne")
      ((tdBinAttachOneSpec ws).withCost fun d _ => kTdBinAttachOne * (d.B0 + 1)) :=
    (tdBinAttachOne_meets
      (hbind "tdBinAttachOne" (fun i => tdBinAttachOne (i "copy")) (by first | mem_step | simp [tdBinarizeMod]))
      hcopy).withCost_mono fun d _ => by dsimp only [kTdBinAttachOne]; wr_nlinarith
  have h2 := tdBinarizeNode_meets
    (hbind "tdBinarizeNode" (fun i => tdBinarizeNode (i "tdCountChildren") (i "tdBinAttachOne"))
      (by first | mem_step | simp [tdBinarizeMod])) hcnt h1
  exact tdBinarizeTree_meets
    (hbind "tdBinarizeTree" (fun i => tdBinarizeTree (i "tdBinarizeNode"))
      (by first | mem_step | simp [tdBinarizeMod])) h2

/-- Uniform-constant verification of `"rcShallowLoop"` in `shallowDriverMod`. -/
theorem rcShallowLoop_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (hs : shallowTDMod.Placed prog idx)
    (hd : shallowDriverMod.Placed prog idx) :
    Meets ws prog (idx "rcShallowLoop")
      ((rcShallowLoopSpec ws).withCost fun d _ => kRcShallowLoop * (d.alive0 * (d.B0 + 1) + 1)) := by
  have hcopy := copy_meets_unif (ws := ws) ha
  have hu2 : Meets ws prog (idx "tdSortedUnion2")
      ((tdSortedUnion2Spec ws).withCost fun (as, bs, _) _ => 90 * (as.length + bs.length + 1)) :=
    (tdSortedUnion2_meets (hs "tdSortedUnion2" (fun _ => tdSortedUnion2)
      (by first | mem_step | simp [shallowTDMod]))).withCost_mono fun (as, bs, _) _ => by dsimp only; wr_omega
  have hu3 : Meets ws prog (idx "tdSortedUnion3")
      ((tdSortedUnion3Spec ws).withCost fun (as, bs, cs, _, _) _ =>
        kTdSortedUnion3 * (as.length + bs.length + cs.length + 1)) := by
    have hm := tdSortedUnion3_meets (Tu2 := fun a b => 90 * (a + b + 1))
      (hs "tdSortedUnion3" (fun i => tdSortedUnion3 (i "tdSortedUnion2")) (by first | mem_step | simp [shallowTDMod]))
      hu2 (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left 90 (by wr_omega))
    exact hm.withCost_mono fun (as, bs, cs, _, _) _ => by dsimp only [kTdSortedUnion3]; wr_omega
  have huc : Meets ws prog (idx "rcUniqueChild")
      ((rcUniqueChildSpec ws).withCost fun _ _ => 30 * 1) :=
    (rcUniqueChild_meets (hs "rcUniqueChild" (fun _ => rcUniqueChild)
      (by first | mem_step | simp [shallowTDMod]))).withCost_mono fun _ _ => by wr_omega
  have hpr : Meets ws prog (idx "rcPassRake")
      ((rcPassRakeSpec ws).withCost fun d _ => 85 * (d.alive + 1)) :=
    (rcPassRake_meets (hs "rcPassRake" (fun _ => rcPassRake)
      (by first | mem_step | simp [shallowTDMod]))).withCost_mono fun d _ => by wr_omega
  have hpc : Meets ws prog (idx "rcPassCompress")
      ((rcPassCompressSpec ws).withCost fun d _ => kRcPassCompress * (d.alive + 1)) :=
    (rcPassCompress_meets (Tuc := 30 * 1)
      (hs "rcPassCompress" (fun i => rcPassCompress (i "rcUniqueChild")) (by first | mem_step | simp [shallowTDMod]))
      huc).withCost_mono fun d _ => by dsimp only [kRcPassCompress]; wr_omega
  have hzr : Meets ws prog (idx "rcZeroTail")
      ((rcZeroTailSpec ws).withCost fun (k, B3) _ => 40 * (B3 - k + 1)) :=
    (rcZeroTail_meets (hs "rcZeroTail" (fun _ => rcZeroTail)
      (by first | mem_step | simp [shallowTDMod]))).withCost_mono fun (k, B3) _ => by dsimp only; wr_omega
  have hrk1 : Meets ws prog (idx "rcApplyRakeOne")
      ((rcApplyRakeOneSpec ws).withCost fun d _ => kRcApplyRakeOne * (d.B0 + 1)) :=
    (rcApplyRakeOne_meets
      (Tu3 := fun a b c => kTdSortedUnion3 * (a + b + c + 1))
      (Tzero := fun l => 40 * (l + 1))
      (hs "rcApplyRakeOne" (fun i => rcApplyRakeOne (i "tdSortedUnion3") (i "rcZeroTail"))
        (by first | mem_step | simp [shallowTDMod]))
      hu3 (fun _ _ _ _ _ _ h1 h2 h3 => Nat.mul_le_mul_left kTdSortedUnion3 (by wr_omega))
      hzr (fun _ _ h => Nat.mul_le_mul_left 40 (by wr_omega))).withCost_mono fun d _ => by
        dsimp only [kRcApplyRakeOne, kTdSortedUnion3]; wr_omega
  have hcp1 : Meets ws prog (idx "rcApplyCompOne")
      ((rcApplyCompOneSpec ws).withCost fun d _ => kRcApplyCompOne * (d.B0 + 1)) :=
    (rcApplyCompOne_meets
      (Tu3 := fun a b c => kTdSortedUnion3 * (a + b + c + 1))
      (Tzero := fun l => 40 * (l + 1))
      (Tcopy := fun l => kUnifCopy * (l + 1))
      (hs "rcApplyCompOne" (fun i => rcApplyCompOne (i "tdSortedUnion3") (i "rcZeroTail") (i "copy"))
        (by first | mem_step | simp [shallowTDMod]))
      hu3 (fun _ _ _ _ _ _ h1 h2 h3 => Nat.mul_le_mul_left kTdSortedUnion3 (by wr_omega))
      hzr (fun _ _ h => Nat.mul_le_mul_left 40 (by wr_omega)) hcopy).withCost_mono fun d _ => by
        dsimp only [kRcApplyCompOne, kTdSortedUnion3, kUnifCopy]; wr_omega
  have hcm : Meets ws prog (idx "rcCompactActive")
      ((rcCompactActiveSpec ws).withCost fun d _ => 80 * (d.alive + 1)) :=
    (rcCompactActive_meets (hs "rcCompactActive" (fun _ => rcCompactActive)
      (by first | mem_step | simp [shallowTDMod]))).withCost_mono fun d _ => by wr_omega
  have hrkStep := rcApplyRakeStep_meets (Trk := fun B => kRcApplyRakeOne * (B + 1))
    (hd "rcApplyRakeStep" (fun i => rcApplyRakeStep (i "rcApplyRakeOne"))
      (List.Mem.head _)) hrk1
  have hrkP : Meets ws prog (idx "rcApplyRakePass")
      ((rcApplyRakePassSpec ws).withCost fun d _ => kRcApplyRakePass * (d.alive * (d.B0 + 1) + 1)) :=
    (rcApplyRakePass_meets (Tstep := fun B => kRcApplyRakeOne * (B + 1) + 60)
      (hd "rcApplyRakePass" (fun i => rcApplyRakePass (i "rcApplyRakeStep"))
        (List.Mem.tail _ (List.Mem.head _))) hrkStep).withCost_mono fun d _ => by
      dsimp only [kRcApplyRakePass]
      have h1 : kRcApplyRakeOne * (d.B0 + 1) + 60 + 40 ≤ (kRcApplyRakeOne + 100) * (d.B0 + 1) := by
        wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.alive h1
      wr_nlinarith
  have hcpStep := rcApplyCompStep_meets (Tcmp := fun B => kRcApplyCompOne * (B + 1))
    (hd "rcApplyCompStep" (fun i => rcApplyCompStep (i "rcApplyCompOne"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hcp1
  have hcpP : Meets ws prog (idx "rcApplyCompPass")
      ((rcApplyCompPassSpec ws).withCost fun d _ => kRcApplyCompPass * (d.alive * (d.B0 + 1) + 1)) :=
    (rcApplyCompPass_meets (Tstep := fun B => kRcApplyCompOne * (B + 1) + 60)
      (hd "rcApplyCompPass" (fun i => rcApplyCompPass (i "rcApplyCompStep"))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      hcpStep).withCost_mono fun d _ => by
      dsimp only [kRcApplyCompPass]
      have h1 : kRcApplyCompOne * (d.B0 + 1) + 60 + 40 ≤ (kRcApplyCompOne + 100) * (d.B0 + 1) := by
        wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.alive h1
      wr_nlinarith
  have hrnd : Meets ws prog (idx "rcShallowRound")
      ((rcShallowRoundSpec ws).withCost fun d _ => kRcShallowRound * (d.alive * (d.B0 + 1) + 1)) :=
    (rcShallowRound_meets
      (Tpr := fun a => 85 * (a + 1)) (Tpc := fun a => kRcPassCompress * (a + 1))
      (Tar := fun a B => kRcApplyRakePass * (a * (B + 1) + 1))
      (Tac := fun a B => kRcApplyCompPass * (a * (B + 1) + 1))
      (Tcm := fun a => 80 * (a + 1)) (Tcopy := fun a => kUnifCopy * (a + 1))
      (hd "rcShallowRound" (fun i => rcShallowRound (i "rcPassRake") (i "rcPassCompress")
        (i "rcApplyRakePass") (i "rcApplyCompPass") (i "rcCompactActive") (i "copy"))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      hpr hpc hrkP hcpP hcm hcopy (fun _ _ h => Nat.mul_le_mul_left kUnifCopy (by wr_omega))).withCost_mono
      fun d _ => by
        dsimp only [kRcShallowRound]
        have ha : d.alive ≤ d.alive * (d.B0 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have h1 : 85 * (d.alive + 1) ≤ 85 * (d.alive * (d.B0 + 1) + 1) :=
          Nat.mul_le_mul_left 85 (by wr_omega)
        have h2 : kRcPassCompress * (d.alive + 1) ≤ kRcPassCompress * (d.alive * (d.B0 + 1) + 1) :=
          Nat.mul_le_mul_left kRcPassCompress (by wr_omega)
        have h5 : 80 * (d.alive + 1) ≤ 80 * (d.alive * (d.B0 + 1) + 1) :=
          Nat.mul_le_mul_left 80 (by wr_omega)
        have h6 : kUnifCopy * (d.alive + 1) ≤ kUnifCopy * (d.alive * (d.B0 + 1) + 1) :=
          Nat.mul_le_mul_left kUnifCopy (by wr_omega)
        wr_nlinarith
  exact (rcShallowLoop_meets
    (hd "rcShallowLoop" (fun i => rcShallowLoop (i "rcShallowRound"))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _))))))) hrnd).withCost_mono fun d _ => by
    dsimp only [kRcShallowLoop, kRcShallowRound, kRcPassCompress,
      kRcApplyRakePass, kRcApplyCompPass, kRcApplyRakeOne, kRcApplyCompOne, kTdSortedUnion3]
    wr_nlinarith

end ShallowDepsUnif

end MinorDecomp.Dyn
