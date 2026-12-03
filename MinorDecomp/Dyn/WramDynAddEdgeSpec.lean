module

public import MinorDecomp.Dyn.WramDynInitPre
public import MinorDecomp.Dyn.WramDynDelEdge
public import MinorDecomp.Dyn.WramRefineDriverSpec
public import MinorDecomp.Dyn.WramStrengthenSpec
public import MinorDecomp.Dyn.DynMSO2Params

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Credits-Form Operation Specification of `dynAddEdge` (`WramDynAddEdgeSpec`)

Defines the layer-2 operation specification `dynAddEdgeOpSpec` of `dynAddEdge` in the credits form
(matching `refRefineSpec` in `MinorDecomp/Dyn/WramRefineDriverSpec.lean`):

* `DynAddEdgeIn`: input bundle carrying the active header `h`, arrays `a`, colored graph `s`,
  annotated tree decomposition `D`, node-ID map `nid`, and endpoints `u, v < s.n` with `u ≠ v`.
* `dynAddEdgeUnit M k numColors φ` (`@[irreducible]`): the per-node work unit `refRefineUnit M k Q`
  matching `RefRefineIn.unit`.
* `dynAddEdgeStepBound M k n`: the input-only amortized step bound of `dynStepAmort_le`
  (`DynMSO2Params.lean`), dominating both the fast path (`O(heightL + 1)`) and the slow path
  (`dynStrengthen` potential jump and `refPotSlack` plus `dynImproveHeight` overhead).
* `dynAddEdgeAmortWork M k numColors φ n`: `dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n`.
* `dynAddEdgeOpSpec ws M k numColors φ K`: pre owns `DynTDCoreHeap`, the zero scratch prefix, the
  remaining scratch block, and `$ (K * (unit * tdPotential (leanDynWidth k) D))` credits under the
  treewidth-`≤ k` promises on `s` and `s.addEdge u v`, `s(u, v) ∉ s.edges`, `h.scrSize = dynInitScrSize`,
  and `hp + dynWsNeed < 2 ^ ws`; post yields `h'` (`h'.FixedEq h`), `a'`, `m'`, `D'`, `nid'`
  satisfying `DynTDCoreValid` and both steady-state thresholds for `s.addEdge u v`, restoring the
  zero scratch prefix and returning `$ (K * (unit * tdPotential (leanDynWidth k) D'))` credits.
* `dynAddEdgeAmortWork_le_dynAmortizedCost`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Input Bundle, Work Unit, and Amortized Cost -/

section DynAddEdgeSpecDef

/-- Named input bundle for `dynAddEdgeOpSpec`. -/
structure DynAddEdgeIn (numColors : ℕ) where
  m : ℕ
  hp : ℕ
  b : ℕ
  h : DynHdr
  a : DynTDArrays
  s : ColoredGraph numColors
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ
  u : ℕ
  v : ℕ
  hu : u < s.n
  hv : v < s.n
  hne : u ≠ v

/-- Per-node work unit of `dynAddEdge`, equal to `refRefineUnit M k Q` (as in `RefRefineIn.unit`).
Marked `@[irreducible]` so credit arithmetic never unfolds the witness automaton. -/
@[irreducible] def dynAddEdgeUnit (M k numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  refRefineUnit M k (witnessDTA (dynEllAut k) numColors φ).numStates

lemma dynAddEdgeUnit_def (M k numColors : ℕ) (φ : MSO2Formula numColors) :
    dynAddEdgeUnit M k numColors φ =
      refRefineUnit M k (witnessDTA (dynEllAut k) numColors φ).numStates := by
  rw [dynAddEdgeUnit]

/-- Input-only amortized step bound of one `dynAddEdge` call (matching `dynStepAmort_le` in
`DynMSO2Params.lean`): dominates the root-path length `H + 1`, the `refPotSlack` of
`dynStrengthen`, and the potential increase from `addVertexOnPrefix`. -/
def dynAddEdgeStepBound (M k n : ℕ) : ℕ :=
  let ℓ := leanDynWidth k
  let C := leanRefinePotConst M k (leanSmallClosureC k)
  let H := leanHeightLimitLin M k n
  2 * H + 15 * C * H ^ 2 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) +
    4 * gFun ℓ (ℓ + 2) * H ^ 2

/-- Named input-only amortized work function for `dynAddEdge`:
`unit * (dynStrengthenWork M k Q n + dynAddEdgeStepBound M k n + 1)`.
Its cost in `dynAddEdgeOpSpec` is `K * dynAddEdgeAmortWork M k numColors φ d.s.n`, paying for:
* `K * (unit * dynStrengthenWork)` on the slow-path `dynStrengthen` call,
* `K * unit` on the slow-path `dynImproveHeight` call, and
* `K_fast * dynDelEdgeCost + O(1) ≤ K * (unit * dynAddEdgeStepBound)` on both branches. -/
def dynAddEdgeAmortWork (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  dynAddEdgeUnit M k numColors φ *
    (dynStrengthenWork M k (witnessDTA (dynEllAut k) numColors φ).numStates n +
      dynAddEdgeStepBound M k n + 1)

/-- **Credits-form layer-2 operation specification of `dynAddEdge`** (`args = [b, u, v]`).

* **Pre:** owns `DynTDCoreHeap`, the zero scratch prefix `Assn.list h.pScr (replicate (dynScrZeroWords h) 0)`,
  the remaining scratch block, and `$ (K * (unit * tdPotential (leanDynWidth k) D))` credits, under
  the steady-state invariant (`DynTDCoreValid`, `m < shrinkT`, `height < heightL`,
  `h.scrSize = dynInitScrSize`), the treewidth-`≤ k` promises on `s` and `s.addEdge u v`,
  `s(u, v) ∉ s.edges`, and the linear word-size bound `hp + dynWsNeed < 2 ^ ws`.
* **Post:** returns `h'` (`h'.FixedEq h`), `a'`, `m'`, `D'`, `nid'` valid for `s.addEdge u v` with
  both steady-state thresholds restored, the zero scratch prefix zero again, and
  `$ (K * (unit * tdPotential (leanDynWidth k) D'))` credits returned. -/
noncomputable def dynAddEdgeOpSpec (ws M k numColors : ℕ) (φ : MSO2Formula numColors) (K : ℕ) :
    Spec (DynAddEdgeIn numColors) where
  pre := fun d args =>
    ⌜args = [d.b, d.u, d.v] ∧
      d.b = d.hp ∧
      d.s.HasTreewidthAtMost k ∧
      s(d.u, d.v) ∉ d.s.edges ∧
      (d.s.addEdge d.hu d.hv d.hne).HasTreewidthAtMost k ∧
      DynTDCoreValid M k φ d.h d.a d.s d.D d.nid ∧
      d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      d.h.scrSize = dynInitScrSize M k d.s.n ∧
      d.h.pScr + d.h.scrSize ≤ d.hp + dynInitSpace M k numColors φ d.s.n ∧
      d.hp + dynWsNeed M k numColors φ d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap d.b d.h d.a d.s φ *
    Assn.list d.h.pScr (List.replicate (dynScrZeroWords d.h) 0) *
    Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h) *
    $ ((K * (dynAddEdgeUnit M k numColors φ *
        tdPotential (leanDynWidth k) d.D.toRootedTD) : ℕ) : ℤ)
  post := fun d args _ =>
    ⨆ (m' : ℕ) (h' : DynHdr) (a' : DynTDArrays) (D' : AnnotatedTD (Fin m'))
      (nid' : Fin m' → ℕ),
      ⌜args = [d.b, d.u, d.v] ∧
        h'.FixedEq d.h ∧
        DynTDCoreValid M k φ h' a' (d.s.addEdge d.hu d.hv d.hne) D' nid' ∧
        m' < leanShrinkThreshLin M k (d.s.addEdge d.hu d.hv d.hne).n ∧
        D'.tree.height D'.tree.root <
          leanHeightLimitLin M k (d.s.addEdge d.hu d.hv d.hne).n⌝ *
      DynTDCoreHeap d.b h' a' (d.s.addEdge d.hu d.hv d.hne) φ *
      Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') *
      $ ((K * (dynAddEdgeUnit M k numColors φ *
          tdPotential (leanDynWidth k) D'.toRootedTD) : ℕ) : ℤ)

end DynAddEdgeSpecDef

/-! ## Section 2: Cost-Domination Lemmas -/

section DynAddEdgeSpecLemmas

/-- `dynStrengthenWork M k Q n + dynAddEdgeStepBound M k n + 1 ≤ 4 * unit * dynAddEdgeStepBound M k n`. -/
lemma dynStrengthenWork_add_stepBound_le (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) :
    dynStrengthenWork M k (witnessDTA (dynEllAut k) numColors φ).numStates n +
      dynAddEdgeStepBound M k n + 1 ≤
    4 * dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n := by
  rw [dynAddEdgeUnit_def]
  unfold dynStrengthenWork dynAddEdgeStepBound refRefineUnit refRefineSizeFactor refRefineNodeWork
  dsimp only
  wr_set c := leanSmallClosureC k
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set Q := (witnessDTA ell numColors φ).numStates
  wr_set H := leanHeightLimitLin M k n
  wr_set SB := 2 * H + 15 * leanRefinePotConst M k c * H ^ 2 *
      (Nat.log 2 (leanShrinkThreshLin M k n) + 1) +
      4 * gFun (leanDynWidth k) (leanDynWidth k + 2) * H ^ 2
  wr_set sf := (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
      (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2
  wr_set nw := zetaNodeStepCost (2 * k + 1) (c + ell) c ell (zetaMaxEntries (2 * k + 1) (c + ell) ell) +
      zetaTraceStepCost (2 * k + 1) (c + ell) c ell (zetaMaxEntries (2 * k + 1) (c + ell) ell) +
      bkMaxNodes (c + ell) + zetaMaxEntries (2 * k + 1) (c + ell) ell +
      refComputeProfCost c ell + clEvalCost c ell + witEvalCost ell Q + 1
  have hH_pos : 1 ≤ H :=
    le_trans (by wr_omega : 1 ≤ leanHeightStepCLin M k n + 1) (le_max_right _ _)
  have hB19 : 19 ≤ B := dynBagCap_ge_19 k
  have hsf_ge_2 : 2 ≤ sf := by
    have h1 : 1 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 :=
      Nat.mul_pos (by wr_omega) (Nat.pow_pos (by wr_omega))
    have h2 : 2 ≤ 2 ^ (B + 2) := by
      have : 2 ^ 1 ≤ 2 ^ (B + 2) := Nat.pow_le_pow_right (by decide) (by wr_omega)
      wr_omega
    have h3 : 1 ≤ (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (by wr_omega)) (Nat.pow_pos (by wr_omega))
    have h4 : 2 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) :=
      le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    have h5 : (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
        ((B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2) = sf := by dsimp only [sf]; ring
    rw [← h5]; exact le_trans h4 (Nat.le_mul_of_pos_right _ h3)
  have hB2_le_sf : B ^ 2 + ell + 4 ≤ sf := by
    have hlin : B ^ 2 + ell + 4 ≤ (B + 1) ^ 2 := by
      have : ell ≤ B := by unfold B dynBagCap; wr_omega
      wr_nlinarith
    have h1 : 1 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) :=
      Nat.mul_pos (Nat.mul_pos (by wr_omega) (Nat.pow_pos (by wr_omega))) (Nat.pow_pos (by decide))
    have h2 : 1 ≤ (9 * (2 * k + 1) + 9) ^ 2 := Nat.pow_pos (by wr_omega)
    have h3 : (B + 1) ^ 2 ≤
        (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) * (B + 1) ^ 2 :=
      Nat.le_mul_of_pos_left _ h1
    exact le_trans hlin (le_trans h3 (Nat.le_mul_of_pos_right _ h2))
  have hnw_pos : 1 ≤ nw := by wr_omega
  have hunit_pos : 1 ≤ sf * nw := Nat.mul_pos (by wr_omega) hnw_pos
  have hwork_le_unit : clEvalCost c ell + witEvalCost ell Q + B ^ 2 + ell + 4 ≤ 2 * (sf * nw) := by
    have h1 : clEvalCost c ell + witEvalCost ell Q ≤ nw := by wr_omega
    have h2 : nw ≤ sf * nw := Nat.le_mul_of_pos_left nw (by wr_omega)
    have h3 : B ^ 2 + ell + 4 ≤ sf * nw := le_trans hB2_le_sf (Nat.le_mul_of_pos_right sf hnw_pos)
    wr_omega
  have h2H1 : (2 * H + 1) * (clEvalCost c ell + witEvalCost ell Q + B ^ 2 + ell + 4) ≤
      3 * (sf * nw) * SB := by
    have hSB : 2 * H + 1 ≤ 3 * H := by wr_omega
    have hH_SB : 2 * H ≤ SB := by dsimp only [SB]; wr_omega
    have hmul : (2 * H + 1) * (clEvalCost c ell + witEvalCost ell Q + B ^ 2 + ell + 4) ≤
        (3 * H) * (2 * (sf * nw)) := Nat.mul_le_mul hSB hwork_le_unit
    have heq : 3 * H * (2 * (sf * nw)) = 3 * (sf * nw) * (2 * H) := by ring
    exact le_trans hmul (by rw [heq]; exact Nat.mul_le_mul_left _ hH_SB)
  have hSB_pos : 2 ≤ SB := by dsimp only [SB]; wr_omega
  have hpart1 : 2 * gFun (leanDynWidth k) (leanDynWidth k + 2) * H ^ 2 +
      5 * leanRefinePotConst M k c * H ^ 2 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) +
      SB + 2 ≤ 2 * SB := by
    have h1 : 2 * gFun (leanDynWidth k) (leanDynWidth k + 2) * H ^ 2 ≤
        4 * gFun (leanDynWidth k) (leanDynWidth k + 2) * H ^ 2 :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : 5 * leanRefinePotConst M k c * H ^ 2 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) ≤
        15 * leanRefinePotConst M k c * H ^ 2 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
    dsimp only [SB]; wr_linarith
  have h2SB : 2 * SB ≤ (sf * nw) * SB := by
    have h2u : 2 ≤ sf * nw := le_trans hsf_ge_2 (Nat.le_mul_of_pos_right sf hnw_pos)
    exact Nat.mul_le_mul_right SB h2u
  have h4eq : 4 * (sf * nw) * SB = 3 * (sf * nw) * SB + (sf * nw) * SB := by ring
  wr_linarith

/-- `K * dynAddEdgeAmortWork M k numColors φ n` fits in `dynAmortizedCost c₀ n` whenever
`2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k ≤ c₀`. -/
theorem dynAddEdgeAmortWork_le_dynAmortizedCost {M k numColors K c₀ : ℕ}
    (hM : 1 ≤ M) (φ : MSO2Formula numColors) (n : ℕ)
    (hc : 2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k ≤ c₀) :
    K * dynAddEdgeAmortWork M k numColors φ n ≤ dynAmortizedCost c₀ n := by
  have h1 := dynStrengthenWork_add_stepBound_le M k numColors φ n
  have h2 : K * dynAddEdgeAmortWork M k numColors φ n ≤
      (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * dynAddEdgeStepBound M k n := by
    unfold dynAddEdgeAmortWork
    calc K * (dynAddEdgeUnit M k numColors φ *
          (dynStrengthenWork M k (witnessDTA (dynEllAut k) numColors φ).numStates n +
            dynAddEdgeStepBound M k n + 1))
        ≤ K * (dynAddEdgeUnit M k numColors φ *
          (4 * dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n)) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ h1)
      _ = (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * dynAddEdgeStepBound M k n := by ring
  exact le_trans h2 (dynStepAmort_le hM k n hc)

/-- The fast-path cost `dynDelEdgeCost M k numColors φ n` is bounded by
`8 * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n)`. -/
theorem dynDelEdgeCost_le_unit_mul_stepBound (M k numColors : ℕ) (φ : MSO2Formula numColors)
    (n : ℕ) :
    dynDelEdgeCost M k numColors φ n ≤
      8 * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n) := by
  unfold dynDelEdgeCost dynDelEdgeWorkFactor dynAddEdgeStepBound
  rw [dynAddEdgeUnit_def]
  unfold refRefineUnit refRefineSizeFactor refRefineNodeWork
  dsimp only
  have hH_pos : 1 ≤ leanHeightLimitLin M k n :=
    le_trans (by wr_omega : 1 ≤ leanHeightStepCLin M k n + 1) (le_max_right _ _)
  have hH_le : leanHeightLimitLin M k n + 1 ≤
      2 * leanHeightLimitLin M k n +
        15 * leanRefinePotConst M k (leanSmallClosureC k) * leanHeightLimitLin M k n ^ 2 *
          (Nat.log 2 (leanShrinkThreshLin M k n) + 1) +
        4 * gFun (leanDynWidth k) (leanDynWidth k + 2) * leanHeightLimitLin M k n ^ 2 := by
    wr_omega
  wr_set c := leanSmallClosureC k
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set Q := (witnessDTA ell numColors φ).numStates
  have hB19 : 19 ≤ B := dynBagCap_ge_19 k
  have hsf_ge : 8 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
      (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 := by
    have h1 : 1 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 :=
      Nat.mul_pos (by wr_omega) (Nat.pow_pos (by wr_omega))
    have h2 : 8 ≤ 2 ^ (B + 2) := by
      have : 2 ^ 3 ≤ 2 ^ (B + 2) := Nat.pow_le_pow_right (by decide) (by wr_omega)
      wr_omega
    have h3 : 1 ≤ (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (by wr_omega)) (Nat.pow_pos (by wr_omega))
    have h4 : 8 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) :=
      le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    have h5 : (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
        ((B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2) =
        (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
        (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 := by ring
    rw [← h5]
    exact le_trans h4 (Nat.le_mul_of_pos_right _ h3)
  have hB_le_sf : B + 1 + (ell + 2) + (ell + 2) + 4 ≤
      (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
        (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 := by
    have hlin : B + 1 + (ell + 2) + (ell + 2) + 4 ≤ (B + 1) ^ 2 := by
      have : ell ≤ B := by unfold B dynBagCap; wr_omega
      wr_nlinarith
    have h1 : 1 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) :=
      Nat.mul_pos (Nat.mul_pos (by wr_omega) (Nat.pow_pos (by wr_omega))) (Nat.pow_pos (by decide))
    have h2 : 1 ≤ (9 * (2 * k + 1) + 9) ^ 2 := Nat.pow_pos (by wr_omega)
    have h3 : (B + 1) ^ 2 ≤
        (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) * (B + 1) ^ 2 :=
      Nat.le_mul_of_pos_left _ h1
    exact le_trans hlin (le_trans h3 (Nat.le_mul_of_pos_right _ h2))
  wr_set sf := (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
      (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2
  wr_set nw := zetaNodeStepCost (2 * k + 1) (c + ell) c ell (zetaMaxEntries (2 * k + 1) (c + ell) ell) +
      zetaTraceStepCost (2 * k + 1) (c + ell) c ell (zetaMaxEntries (2 * k + 1) (c + ell) ell) +
      bkMaxNodes (c + ell) + zetaMaxEntries (2 * k + 1) (c + ell) ell +
      refComputeProfCost c ell + clEvalCost c ell + witEvalCost ell Q + 1
  have hwf_le : (B + 1) + (clEvalCost c ell + ell + 2) + (witEvalCost ell Q + ell + 2) + 4 ≤
      8 * (sf * nw) := by
    have hcl_le : clEvalCost c ell ≤ nw := by wr_omega
    have hwit_le : witEvalCost ell Q ≤ nw := by wr_omega
    have h1_le : 1 ≤ nw := by wr_omega
    have ha : clEvalCost c ell + witEvalCost ell Q ≤ 2 * nw := by wr_omega
    have hb : 2 * nw ≤ 2 * (sf * nw) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by wr_omega))
    have hc : B + 1 + (ell + 2) + (ell + 2) + 4 ≤ sf * nw :=
      le_trans hB_le_sf (Nat.le_mul_of_pos_right sf h1_le)
    wr_omega
  calc ((B + 1) + (clEvalCost c ell + ell + 2) + (witEvalCost ell Q + ell + 2) + 4) *
        (leanHeightLimitLin M k n + 1)
      ≤ (8 * (sf * nw)) * _ := Nat.mul_le_mul hwf_le hH_le
    _ = 8 * (sf * nw * _) := by ring

end DynAddEdgeSpecLemmas

end MinorDecomp.Dyn
