module

public import MinorDecomp.Dyn.WramDynInitPre
public import MinorDecomp.Dyn.WramDynDelEdge
public import MinorDecomp.Dyn.WramRefineDriverSpec
public import MinorDecomp.Dyn.WramStrengthenSpec
public import MinorDecomp.Dyn.DynMSO2Params

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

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

private lemma refRefineSizeFactor_bounds (M k : ℕ) :
    8 ≤ refRefineSizeFactor M k ∧
    dynBagCap k ^ 2 + dynEllAut k + 4 ≤ refRefineSizeFactor M k := by
  unfold refRefineSizeFactor
  set c := leanSmallClosureC k
  set ell := dynEllAut k
  set B := dynBagCap k
  have hB19 : 19 ≤ B := dynBagCap_ge_19 k
  have hellB : ell ≤ B := by unfold ell B dynBagCap; wr_omega
  have h1 : 1 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos M) (Nat.pow_pos (Nat.succ_pos _))
  have h2 : 8 ≤ 2 ^ (B + 2) := by
    change 2 ^ 3 ≤ 2 ^ (B + 2); exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 1 ≤ (9 * (2 * k + 1) + 9) ^ 2 := Nat.pow_pos (by omega)
  have hB1 : 1 ≤ (B + 1) ^ 2 := Nat.pow_pos (by omega)
  have h12 : 8 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) :=
    le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  have hsf8 : 8 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
      (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 :=
    le_trans h12 (le_trans (Nat.le_mul_of_pos_right _ hB1) (Nat.le_mul_of_pos_right _ h3))
  have hlin : B ^ 2 + ell + 4 ≤ (B + 1) ^ 2 := by
    rw [Nat.pow_two (B + 1), Nat.pow_two B, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hsfB : B ^ 2 + ell + 4 ≤ (M + 1) * (clMaxVerts c ell + 1) ^ 2 * 2 ^ (B + 2) *
      (B + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 :=
    le_trans hlin (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ _)) (Nat.le_mul_of_pos_right _ h3))
  exact ⟨hsf8, hsfB⟩

private lemma dynStrengthenWork_add_stepBound_arith
    {H C L G cl wit B ell sf nw : ℕ}
    (hH : 1 ≤ H) (hsf : 2 ≤ sf) (hB2 : B ^ 2 + ell + 4 ≤ sf)
    (hnw : 1 ≤ nw) (hclw : cl + wit ≤ nw) :
    let SB := 2 * H + 15 * C * H ^ 2 * (L + 1) + 4 * G * H ^ 2
    (2 * G * H ^ 2 + 5 * C * H ^ 2 * (L + 1) +
      (2 * H + 1) * (cl + wit + B ^ 2 + ell + 4) + 1) + SB + 1 ≤
    4 * (sf * nw) * SB := by
  intro SB
  have hunit : 2 ≤ sf * nw := le_trans hsf (Nat.le_mul_of_pos_right sf hnw)
  have hwork : cl + wit + B ^ 2 + ell + 4 ≤ 2 * (sf * nw) := by
    have h1 : nw ≤ sf * nw := Nat.le_mul_of_pos_left nw (by omega)
    have h2 : B ^ 2 + ell + 4 ≤ sf * nw := le_trans hB2 (Nat.le_mul_of_pos_right sf hnw)
    omega
  have h2H1 : (2 * H + 1) * (cl + wit + B ^ 2 + ell + 4) ≤ 3 * (sf * nw) * SB := by
    have hmul := Nat.mul_le_mul (show 2 * H + 1 ≤ 3 * H by omega) hwork
    have heq : 3 * H * (2 * (sf * nw)) = 3 * (sf * nw) * (2 * H) := by
      rw [Nat.mul_assoc 3 H, Nat.mul_comm H (2 * (sf * nw)), ← Nat.mul_assoc 3,
        Nat.mul_comm 2 (sf * nw), ← Nat.mul_assoc 3, Nat.mul_assoc (3 * (sf * nw)) 2 H]
    exact le_trans hmul (by rw [heq]; exact Nat.mul_le_mul_left _ (by dsimp only [SB]; omega))
  have hpart1 : 2 * G * H ^ 2 + 5 * C * H ^ 2 * (L + 1) + SB + 2 ≤ 2 * SB := by
    have h1 : 2 * G * H ^ 2 ≤ 4 * G * H ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 5 * C * H ^ 2 * (L + 1) ≤ 15 * C * H ^ 2 * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    dsimp only [SB]; omega
  have h2SB : 2 * SB ≤ (sf * nw) * SB := Nat.mul_le_mul_right SB hunit
  have h4eq : 4 * (sf * nw) * SB = 3 * (sf * nw) * SB + (sf * nw) * SB := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- `dynStrengthenWork M k Q n + dynAddEdgeStepBound M k n + 1 ≤ 4 * unit * dynAddEdgeStepBound M k n`. -/
lemma dynStrengthenWork_add_stepBound_le (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) :
    dynStrengthenWork M k (witnessDTA (dynEllAut k) numColors φ).numStates n +
      dynAddEdgeStepBound M k n + 1 ≤
    4 * dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n := by
  rw [dynAddEdgeUnit_def]
  obtain ⟨hsf8, hB2⟩ := refRefineSizeFactor_bounds M k
  have hH : 1 ≤ leanHeightLimitLin M k n :=
    le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  have hnw : 1 ≤ refRefineNodeWork k (witnessDTA (dynEllAut k) numColors φ).numStates := by
    unfold refRefineNodeWork; dsimp only; exact Nat.le_add_left 1 _
  have hclw : clEvalCost (leanSmallClosureC k) (dynEllAut k) +
      witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      refRefineNodeWork k (witnessDTA (dynEllAut k) numColors φ).numStates := by
    unfold refRefineNodeWork; dsimp only
    exact (show ∀ a b c : ℕ, b + c ≤ a + b + c + 1 from fun _ _ _ => by omega) _ _ _
  unfold dynStrengthenWork dynAddEdgeStepBound refRefineUnit; dsimp only
  exact dynStrengthenWork_add_stepBound_arith hH (le_trans (by decide) hsf8) hB2 hnw hclw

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
      _ = (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * dynAddEdgeStepBound M k n :=
          (show ∀ a b c : ℕ, a * (b * (4 * b * c)) = 4 * a * b ^ 2 * c from fun a b c => by ring)
            K (dynAddEdgeUnit M k numColors φ) (dynAddEdgeStepBound M k n)
  exact le_trans h2 (dynStepAmort_le hM k n hc)

private lemma dynDelEdgeCost_arith {H C L G B ell cl wit sf nw : ℕ}
    (hH : 1 ≤ H) (hB : 19 ≤ B) (hellB : ell ≤ B) (hsf : 8 ≤ sf)
    (hB2 : B ^ 2 + ell + 4 ≤ sf) (hnw : 1 ≤ nw) (hclw : cl + wit ≤ nw) :
    let SB := 2 * H + 15 * C * H ^ 2 * (L + 1) + 4 * G * H ^ 2
    ((B + 1) + (cl + ell + 2) + (wit + ell + 2) + 4) * (H + 1) ≤ 8 * (sf * nw * SB) := by
  intro SB
  have hH_le : H + 1 ≤ SB := by dsimp only [SB]; omega
  have hB_le : B + 1 + (ell + 2) + (ell + 2) + 4 ≤ sf := by
    have hsq : 19 * B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right B hB
    omega
  have hwf : (B + 1) + (cl + ell + 2) + (wit + ell + 2) + 4 ≤ 8 * (sf * nw) := by
    have h1 : nw ≤ sf * nw := Nat.le_mul_of_pos_left nw (by omega)
    have h2 : B + 1 + (ell + 2) + (ell + 2) + 4 ≤ sf * nw :=
      le_trans hB_le (Nat.le_mul_of_pos_right sf hnw)
    omega
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul hwf hH_le

/-- The fast-path cost `dynDelEdgeCost M k numColors φ n` is bounded by
`8 * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n)`. -/
theorem dynDelEdgeCost_le_unit_mul_stepBound (M k numColors : ℕ) (φ : MSO2Formula numColors)
    (n : ℕ) :
    dynDelEdgeCost M k numColors φ n ≤
      8 * (dynAddEdgeUnit M k numColors φ * dynAddEdgeStepBound M k n) := by
  rw [dynAddEdgeUnit_def]
  obtain ⟨hsf8, hB2⟩ := refRefineSizeFactor_bounds M k
  have hH : 1 ≤ leanHeightLimitLin M k n :=
    le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  have hB19 : 19 ≤ dynBagCap k := dynBagCap_ge_19 k
  have hellB : dynEllAut k ≤ dynBagCap k := by unfold dynBagCap; wr_omega
  have hnw : 1 ≤ refRefineNodeWork k (witnessDTA (dynEllAut k) numColors φ).numStates := by
    unfold refRefineNodeWork; dsimp only; exact Nat.le_add_left 1 _
  have hclw : clEvalCost (leanSmallClosureC k) (dynEllAut k) +
      witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      refRefineNodeWork k (witnessDTA (dynEllAut k) numColors φ).numStates := by
    unfold refRefineNodeWork; dsimp only
    exact (show ∀ a b c : ℕ, b + c ≤ a + b + c + 1 from fun _ _ _ => by omega) _ _ _
  unfold dynDelEdgeCost dynDelEdgeWorkFactor dynAddEdgeStepBound refRefineUnit; dsimp only
  exact dynDelEdgeCost_arith hH hB19 hellB hsf8 hB2 hnw hclw

end DynAddEdgeSpecLemmas

end MinorDecomp.Dyn
