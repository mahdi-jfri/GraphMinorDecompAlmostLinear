module

public import MinorDecomp.Drivers.SmallSocietyCheck
public import MinorDecomp.Drivers.SmallSocietyBounds
import Mathlib.Computability.Partrec
import Lean.Elab.Tactic
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

/-- Bound the candidate length and every digit of a candidate. -/
def smallSocietyWordBound (N : ℕ) : ℕ := 200 * (N + 2)

def smallSocietySearchDegree : ℕ := 20

/-- The heap begins with the output header, the candidate, and the checker context. -/
def smallSocietySearchUsed (q N : ℕ) : ℕ :=
  2 + smallSocietyWordBound N + 5 +
    smallSocietySpace smallSocietyCheckDegree q (N + smallSocietyWordBound N)

/-- The total search cost allows initialization and one bounded scan over all lengths. -/
def smallSocietySearchTime (q N : ℕ) : ℕ :=
  let lim := smallSocietyWordBound N
  scanFirstAnswerCost (smallSocietyCheckTime q N lim + 200) lim (lim + 1) + 1000

/-- The space exponent is fixed for the whole search, including on empty graphs. -/
theorem smallSocietySearchUsed_le {q N : ℕ} (hq : 4 ≤ q) :
    smallSocietySearchUsed q N ≤ smallSocietySpace smallSocietySearchDegree q N := by
  let B := q + N + 2
  let L := smallSocietyWordBound N
  have hB : 6 ≤ B := by dsimp only [B]; wr_omega
  have hL : L + 7 ≤ 200 * B := by dsimp only [L, B, smallSocietyWordBound]; wr_omega
  have hCube : 201 ≤ B ^ 3 := le_trans (by decide : 201 ≤ 6 ^ 3) (Nat.pow_le_pow_left hB _)
  have hBL : B + L ≤ B ^ 4 := by
    rw [show B ^ 4 = B ^ 3 * B from Nat.pow_succ _ _]
    exact le_trans (by wr_omega : B + L ≤ 201 * B) (Nat.mul_le_mul_right B hCube)
  have hHead : 2 + L + 5 ≤ B ^ 20 := by
    have hh : 200 * B ≤ B ^ 4 := by
      rw [show B ^ 4 = B ^ 3 * B from Nat.pow_succ _ _]
      exact Nat.mul_le_mul_right B (by wr_omega)
    exact (show 2 + L + 5 ≤ 200 * B by wr_omega).trans
      (hh.trans (Nat.pow_le_pow_right (by wr_omega) (by decide)))
  have hCheck : (B + L) ^ 5 ≤ B ^ 20 := by
    rw [show B ^ 20 = (B ^ 4) ^ 5 by rw [← pow_mul]]
    exact Nat.pow_le_pow_left hBL _
  unfold smallSocietySearchUsed smallSocietySpace smallSocietyCheckDegree smallSocietySearchDegree
  change 2 + L + 5 + (q + (N + L) + 2) ^ 5 ≤ B ^ 21
  rw [show q + (N + L) + 2 = B + L by dsimp only [B]; wr_omega,
    show B ^ 21 = B ^ 20 * B from Nat.pow_succ _ _]
  exact (Nat.add_le_add hHead hCheck).trans (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by wr_omega))

/-- A crooked transaction answer already fits the search bounds. -/
theorem taggedTransaction_fits_smallSocietyWordBound {S : Society} {T : Transaction}
    (h : T.IsTransaction S) :
    (0 :: T.encode).length ≤ smallSocietyWordBound S.size ∧
      ∀ x ∈ 0 :: T.encode, x ≤ smallSocietyWordBound S.size := by
  have hN : S.size = S.graph.n + S.graph.m := rfl
  have hlen := T.tagged_encode_length_le h (fun _ hx => hx)
  refine ⟨by unfold smallSocietyWordBound; wr_omega, fun x hx => ?_⟩
  have hw := T.tagged_encode_words_le h (fun _ hy => hy) hx
  unfold smallSocietyWordBound
  wr_omega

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
