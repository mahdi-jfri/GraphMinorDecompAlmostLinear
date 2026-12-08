module

public import MinorDecomp.Dyn.WramDynOpsUnifCl1
public import MinorDecomp.Dyn.WramGraphExtract
public import MinorDecomp.Dyn.WramLeanShallow
public import MinorDecomp.Dyn.WramPrefixDriver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Uniform-Constant Shrink Dependency Verification (`WramDynOpsUnifShrink`)

Provides program-independent multiplicative constants for `shrinkDriverMod` (`WramShrinkDriver.lean`)
dependencies:

1. `tdLeanToShallow_meets_unif` (delegating to `leanShallowMod_meetsO`).
2. `tdExtractGraph_meets_unif` (`kExtractGraph = 190`).
3. `tdComputeDepths_meets_unif` (`70`), `tdPlaceEdge_meets_unif` (`kTdPlaceEdge = 180`), and
   `tdUpdateTopList_meets_unif` (`kTdUpdateTopList = 260`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD

section ShrinkMiscUnif

/-- Uniform-constant verification of `"tdLeanToShallow"` in `leanShallowMod`. -/
theorem tdLeanToShallow_meets_unif :
    ∃ Klean : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ}
      {leanName : String} {C : ℕ → ℕ} {C' : ℕ},
      1 < 2 ^ ws →
      arrayMod.Placed prog idx →
      adjMod.Placed prog idx →
      bfsMod.Placed prog idx →
      tdDecodeBagsMod.Placed prog idx →
      tdDecodeTreeMod.Placed prog idx →
      tdBinarizeMod.Placed prog idx →
      leanInitMod.Placed prog idx →
      shallowTDMod.Placed prog idx →
      shallowDriverMod.Placed prog idx →
      (leanShallowMod leanName).Placed prog idx →
      Meets ws prog (idx leanName) (leanSpec ws C C') →
      Meets ws prog (idx "tdLeanToShallow")
        ((tdLeanToShallowSpec ws C C').withCost fun d _ =>
          Klean * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) := by
  obtain ⟨Klean, h⟩ := leanShallowMod_meetsO
  exact ⟨Klean, fun _ => h⟩

/-- Uniform multiplicative constant for `tdExtractGraph`. -/
def kExtractGraph : ℕ := 190

/-- Uniform-constant verification of `"tdExtractGraph"` in `graphExtractMod`. -/
theorem tdExtractGraph_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (hg : graphExtractMod.Placed prog idx) :
    Meets ws prog (idx "tdExtractGraph")
      ((tdExtractGraphSpec ws).withCost fun d _ => kExtractGraph * (d.m * (d.B * d.B + 1) + 1)) := by
  have hrow := tdExtractEdgesRow_meets (ws := ws)
    (hg "tdExtractEdgesRow" (fun _ => tdExtractEdgesRow) (by first | mem_step | simp [graphExtractMod]))
  have hbag := tdExtractEdgesBag_meets
    (hg "tdExtractEdgesBag" (fun i => tdExtractEdgesBag (i "tdExtractEdgesRow"))
      (by first | mem_step | simp [graphExtractMod])) hrow
  have hgr := tdExtractGraph_meets
    (hg "tdExtractGraph" (fun i => tdExtractGraph (i "tdExtractEdgesBag"))
      (by first | mem_step | simp [graphExtractMod])) hbag
  refine hgr.withCost_mono fun d _ => ?_
  dsimp only [kExtractGraph]
  have hB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have h1 : d.B * (80 * d.B + 75) + 110 ≤ 190 * (d.B * d.B + 1) := by
    have : d.B * (80 * d.B + 75) = 80 * (d.B * d.B) + 75 * d.B := by ring
    wr_omega
  have h2 := Nat.mul_le_mul_left d.m h1
  have h3 : 190 * (d.m * (d.B * d.B + 1) + 1) = d.m * (190 * (d.B * d.B + 1)) + 190 := by ring
  wr_omega

/-- Uniform multiplicative constant for `tdPlaceEdge`. -/
def kTdPlaceEdge : ℕ := 2 * kClIdxOf + 120

/-- Uniform multiplicative constant for `tdUpdateTopList`. -/
def kTdUpdateTopList : ℕ := (2 * kClIdxOf + 160) + 40

/-- Uniform-constant verification of `"tdComputeDepths"` in `prefixEngineMod`. -/
theorem tdComputeDepths_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (he : prefixEngineMod.Placed prog idx) :
    Meets ws prog (idx "tdComputeDepths")
      ((tdComputeDepthsSpec ws).withCost fun (_, order, _, _) _ => 70 * (order.length + 1)) :=
  (tdComputeDepths_meets (he "tdComputeDepths" (fun _ => tdComputeDepths)
    (by first | mem_step | simp [prefixEngineMod]))).withCost_mono fun (_, order, _, _) _ => by dsimp only; wr_omega

/-- Uniform-constant verification of `"tdPlaceEdge"` in `prefixEngineMod`. -/
theorem tdPlaceEdge_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hc : clCoreMod.Placed prog idx) (he : prefixEngineMod.Placed prog idx) :
    Meets ws prog (idx "tdPlaceEdge")
      ((tdPlaceEdgeSpec ws).withCost fun d _ => kTdPlaceEdge * (d.B + 1)) := by
  have hidx := (clCoreMod_meets_unif (ws := ws) ha ht hc).1
  have hm := tdPlaceEdge_meets (Tidx := fun l => kClIdxOf * (l + 1))
    (he "tdPlaceEdge" (fun i => tdPlaceEdge (i "clIdxOf")) (by first | mem_step | simp [prefixEngineMod]))
    hidx (fun _ _ h => Nat.mul_le_mul_left kClIdxOf (by wr_omega))
  exact hm.withCost_mono fun d _ => by dsimp only [kTdPlaceEdge, kClIdxOf]; wr_omega

/-- Uniform-constant verification of `"tdUpdateTopList"` in `prefixDriverMod`. -/
theorem tdUpdateTopList_meets_unif {ws : ℕ} {recompName : String} {prog : Program}
    {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx) (ht : typSeqMod.Placed prog idx)
    (hc : clCoreMod.Placed prog idx) (he : prefixEngineMod.Placed prog idx)
    (hd : (prefixDriverMod recompName).Placed prog idx) :
    Meets ws prog (idx "tdUpdateTopList")
      ((tdUpdateTopListSpec ws).withCost fun d _ =>
        kTdUpdateTopList * (d.nodes.length * (d.B * d.B + 1) + 1)) := by
  have hidx := (clCoreMod_meets_unif (ws := ws) ha ht hc).1
  have htop1 : Meets ws prog (idx "tdUpdateTopOne")
      ((tdUpdateTopOneSpec ws).withCost fun d _ => (2 * kClIdxOf + 160) * (d.B * d.B + 1)) :=
    (tdUpdateTopOne_meets (Tidx := fun l => kClIdxOf * (l + 1))
      (he "tdUpdateTopOne" (fun i => tdUpdateTopOne (i "clIdxOf")) (by first | mem_step | simp [prefixEngineMod]))
      hidx (fun _ _ h => Nat.mul_le_mul_left kClIdxOf (by wr_omega))).withCost_mono fun d _ => by
        dsimp only [kClIdxOf]
        have hB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
        wr_nlinarith
  have hm := tdUpdateTopList_meets (Tupd := fun B => (2 * kClIdxOf + 160) * (B * B + 1))
    (hd "tdUpdateTopList" (fun i => tdUpdateTopList (i "tdUpdateTopOne")) (List.Mem.head _)) htop1
  exact hm.withCost_mono fun d _ => by
    dsimp only [kTdUpdateTopList, kClIdxOf]
    wr_nlinarith

end ShrinkMiscUnif

end MinorDecomp.Dyn
