module

public import MinorDecomp.Drivers.SmallSocietySearchBounds
import Mathlib.Computability.Partrec
import Lean.Elab.Tactic

/-!
# Computability of the small society search cost

The bound combines polynomial costs with the number of strings
enumerated at the largest length.
-/

public section

namespace MinorDecomp

open Lean Elab Tactic in
private meta partial def proveArithmeticPrimrec (goal : MVarId) : TacticM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let f := target.getAppArgs.back!
  let op := match f with
    | .lam _ _ body _ => body.getAppFn.constName?
    | _ => none
  setGoals [goal]
  match op with
  | some ``HAdd.hAdd | some ``Nat.add =>
    evalTactic (← `(tactic| refine Primrec.nat_add.comp ?_ ?_))
  | some ``HMul.hMul | some ``Nat.mul =>
    evalTactic (← `(tactic| refine Primrec.nat_mul.comp ?_ ?_))
  | some ``HSub.hSub | some ``Nat.sub =>
    evalTactic (← `(tactic| refine Primrec.nat_sub.comp ?_ ?_))
  | some ``HPow.hPow | some ``Nat.pow =>
    evalTactic (← `(tactic| refine (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp ?_ ?_))
  | _ =>
    evalTactic (← `(tactic| first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _))
  for subgoal in ← getGoals do
    proveArithmeticPrimrec subgoal

open Lean Elab Tactic in
local elab "primrec_arithmetic" : tactic => do
  proveArithmeticPrimrec (← getMainGoal)

/-- The explicit budget of the exhaustive search is a computable function of the order and size. -/
theorem smallSocietySearchTime_computable : Computable₂ smallSocietySearchTime := by
  change Computable (fun p : ℕ × ℕ => smallSocietySearchTime p.1 p.2)
  apply Primrec.to_comp
  simp only [smallSocietySearchTime, smallSocietyWordBound, scanFirstAnswerCost, scanDepthRoundCost,
    smallSocietyCheckTime, societyAnswerCheckCost, taggedRenditionCost, renditionArraysBudget,
    renditionArraysCost, mapCheckBudget, mapCheckSpace, renditionMapCheckCost, decodedRenditionCost,
    outerFaceCost, renditionOwnerCost, renditionCellsAndFacesCost, packedCellBudget, packedCellCost,
    renditionCellCost, cellDepthCost, cellDepthLimit, cellCheckSociety, depthTestCost,
    DepthTestData.limit, decodedCrookedBudget, pathListRoundCost, segmentPairCost, checkerSizeSociety,
    Graph.m, List.length_flatMap, List.length_replicate, List.map_replicate, List.sum_replicate_nat,
    Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  primrec_arithmetic

end MinorDecomp
