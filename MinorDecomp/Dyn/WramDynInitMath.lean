module

public import MinorDecomp.Dyn.WramDynLayout
public import MinorDecomp.Dyn.WramDynamicTD
public import MinorDecomp.Dyn.WramRefineDriverSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Bridge for `dynInit` and Dynamic TD Automaton Rebuilds

Provides:
* **Space & word-size accounting (`dynInitSpace`, `dynOpsWsBound`, `dynInitWsExtra`):** exact
  bump-allocation footprint of `dynInit`, closed-form scratch word identity for
  `clAutWrapScrWords`, and linear-in-`n` bounds on `leanHeightLimitLin`, `dynInitSpace`, and
  `dynOpsWsBound`.
* **Heap-indexed empty-graph annotated TD (`emptyHeapTree`, `emptyHeapAT`):** formalizes the
  balanced binary singleton tree decomposition produced by `tdInitEmptyTree` + `tdInitEmptyStats`,
  proving `IsAnnotatedTD`, `IsBinary`, `WidthAtMost (leanDynWidth k)`, exact `depth`/`height`/
  `size`/`component`/`topNode`, strict threshold bounds (`m < leanShrinkThreshLin`,
  `height < leanHeightLimitLin`), and linear initial potential `tdPotential ≤ 2 * gFun ℓ 1 * (n + 1)`.
* **Generic `clAutExtraPre` and `witExtraPre` lemmas** for any valid binary `AnnotatedTD`, plus the
  initialization bridge `emptyHeapAT_coreValid_of_rebuilds` establishing `DynTDCoreValid` after
  `tdInitEmptyTree` + retired-`par` fill + `tdInitEmptyStats` + `clTdRebuildBottomUp` +
  `witTdRebuildBottomUp` + free-ID stack initialization.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Exact Space, Scratch, and Word-Size Bounds -/

section DynInitBounds

/-- Closed-form polynomial expression for `clAutWrapScrWords c ell`, matching the runtime
arithmetic in `dynInit`. -/
lemma clAutWrapScrWords_eq (c ell : ℕ) :
    let Mcl := clMaxVerts c ell
    let Ecl := clEntryWords c ell
    clAutWrapScrWords c ell = 3 * Ecl + 22 * Mcl + 19 * (Mcl * Mcl) := by
  unfold clAutWrapScrWords clEvalScrWords clTransScrWords clTransZScrWords clEnumScrWords
  dsimp only
  ring

/-- Total scratch arena size allocated by `dynInit`: `n + cap` words, plus both
`dynShrinkScrWords M k n` (which covers all rebuild, shrink, and height-improvement scratch) and
`refRefineScrWords M k n` (the scratch required by `refRefine` after the zero prefix). The zero
prefix of `refRefine` has `2 * (n + cap)` words (`dynScrZeroWords`). It fits,
and each of the two scratch sizes fits after it, since each of them is at least `n + cap`
(`n_add_dynCap_le_shrinkScr`, `n_add_dynCap_le_refScr`). -/
def dynInitScrSize (M k n : ℕ) : ℕ :=
  n + dynCap M k n + dynShrinkScrWords M k n + refRefineScrWords M k n

/-- The scratch of `dynShrink` has at least `n + cap` words, since it has `2 cap` words and
`n < shrinkT ≤ cap`. -/
lemma n_add_dynCap_le_shrinkScr {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    n + dynCap M k n ≤ dynShrinkScrWords M k n := by
  have hT : n + 1 ≤ leanShrinkThreshLin M k n := by
    unfold leanShrinkThreshLin
    have hg : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
    have h1 : 1 ≤ 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) :=
      Nat.mul_pos (by wr_omega) hg
    have h2 := Nat.le_mul_of_pos_left (n + 1) h1
    wr_omega
  have hc := dynShrinkThreshLin_le_dynCap M k n
  unfold dynShrinkScrWords
  dsimp only
  wr_omega

/-- The scratch of `refRefine` has at least `n + cap` words, since its factor is positive. -/
lemma n_add_dynCap_le_refScr (M k n : ℕ) : n + dynCap M k n ≤ refRefineScrWords M k n := by
  unfold refRefineScrWords
  have h : 0 < refRefineScrFactor M k := by
    unfold refRefineScrFactor
    dsimp only
    positivity
  have := Nat.le_mul_of_pos_left (dynCap M k n + n + 1) h
  wr_omega

lemma dynScrZero_le_dynInitScrSize {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    2 * (n + dynCap M k n) ≤ dynInitScrSize M k n := by
  have := n_add_dynCap_le_shrinkScr hM k n
  unfold dynInitScrSize
  wr_omega

lemma dynShrinkScrWords_le_dynInitScrSize_sub (M k n : ℕ) :
    dynShrinkScrWords M k n ≤ dynInitScrSize M k n - 2 * (n + dynCap M k n) := by
  have := n_add_dynCap_le_refScr M k n
  unfold dynInitScrSize
  wr_omega

lemma dynShrinkScrWords_le_dynInitScrSize (M k n : ℕ) :
    dynShrinkScrWords M k n ≤ dynInitScrSize M k n := by
  unfold dynInitScrSize; wr_omega

/-- Total number of words allocated by `dynInit` in `[hp + 1, v)` for `(M, k, numColors, φ, n)`. -/
def dynInitArraysWords (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cap := dynCap M k n
  let Scl := dynScl k
  let A := witnessDTA ell numColors φ
  let Q := A.numStates
  let Swit := dynSwit k Q
  let σ := treeAlphabetSize ell (2 ^ numColors) 1
  let witCtxLen := 8 + n + σ * 2 * Q * Q
  let scrSize := dynInitScrSize M k n
  cap + cap + cap + cap + cap * B + cap * (B * B) + cap + cap + cap + cap + n +
    cap * Scl + cap * Swit + 2 + witCtxLen + cap + scrSize

/-- Total bump-heap footprint `[hp + 1, v)` of `dynInit`:
36-word `DynHdr` + 4-word `compileWitnessDTA` output header + `compileWitHeapNeed` + all active
arrays (`dynInitArraysWords`). -/
def dynInitSpace (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  let ell := dynEllAut k
  36 + 4 + compileWitHeapNeed ell numColors φ + dynInitArraysWords M k numColors φ n

/-- Pure scalar word-size bound sufficient for all steady-state dynamic operations (`dynQuery`,
`dynFlipColor`, `dynDelEdge`, `dynAddEdge` fast path, and automaton rebuilds). -/
def dynOpsWsBound (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let cap := dynCap M k n
  let Scl := dynScl k
  let A := witnessDTA ell numColors φ
  let Q := A.numStates
  let Swit := dynSwit k Q
  let σ := treeAlphabetSize ell (2 ^ numColors) 1
  let hL := leanHeightLimitLin M k n
  let clScr := clAutWrapScrWords cCl ell
  let witScr := witEvalScrWords ell
  cap + cap * (B * B) + cap * Scl + cap * Swit + 3 * B + clScr + witScr + hL +
    2 * cCl * (cap + 1) + n + 2 ^ numColors + 3 ^ B + σ * 2 * Q * Q + Q + 256

/-- Extra scalar headroom needed by `dynInit` on top of `hp + 1 + dynInitSpace + r`. -/
def dynInitWsExtra (M k numColors : ℕ) (φ : MSO2Formula numColors) (n B_M : ℕ) : ℕ :=
  let ell := dynEllAut k
  let cCl := leanSmallClosureC k
  let hC := leanHeightStepCLin M k n
  let hL := leanHeightLimitLin M k n
  compileWitWsNeed ell numColors φ + B_M + dynOpsWsBound M k numColors φ n +
    hC + hL + leanRefinePotConst M k cCl * 20 + 256

lemma dynShrinkScrWords_ge_rebuild (M k n : ℕ) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    dynCap M k n + (3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell)) ≤
      dynShrinkScrWords M k n := by
  unfold dynShrinkScrWords
  dsimp only
  wr_omega

lemma dynShrinkScrWords_ge_clRebuild (M k n : ℕ) :
    dynCap M k n + (3 * dynBagCap k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)) ≤
      dynShrinkScrWords M k n := by
  have h1 := dynShrinkScrWords_ge_rebuild M k n
  dsimp only at h1
  have h2 := le_max_left (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k))
    (witEvalScrWords (dynEllAut k))
  wr_omega

lemma dynShrinkScrWords_ge_witRebuild (M k n : ℕ) :
    dynCap M k n + (3 * dynBagCap k + witEvalScrWords (dynEllAut k)) ≤
      dynShrinkScrWords M k n := by
  have h1 := dynShrinkScrWords_ge_rebuild M k n
  dsimp only at h1
  have h2 := le_max_right (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k))
    (witEvalScrWords (dynEllAut k))
  wr_omega

/-- Elementary polynomial bound `Nat.log 2 x ≤ x` and `a + 1 ≤ triNum (a - 1)` for `4 ≤ a`, used
to show `leanHeightLimitLin M k n` is bounded linearly in `n`. -/
lemma succ_le_triNum_pred {a : ℕ} (ha : 4 ≤ a) : a + 1 ≤ triNum (a - 1) := by
  have h2 := two_mul_triNum (a - 1)
  have hsub : a - 1 + 1 = a := by wr_omega
  rw [hsub] at h2
  have hmul : 2 * (a + 1) ≤ (a - 1) * a := by
    have h1 : 3 ≤ a - 1 := by wr_omega
    have h2' : 3 * a ≤ (a - 1) * a := Nat.mul_le_mul_right a h1
    wr_omega
  wr_omega

/-- Helper: `(k + 1)^4 ≤ 256 * 2^k` for every `k : ℕ`. -/
private lemma pow4_le_256_pow2 (k : ℕ) : (k + 1) ^ 4 ≤ 256 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 16
    · interval_cases k <;> decide
    · have hk16 : 17 ≤ k + 1 := by wr_omega
      have h1 : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
        wr_set t := k + 1
        have ht : 17 ≤ t := hk16
        have hsq : t ^ 2 ≥ 17 * t := by wr_nlinarith
        have hcube : t ^ 3 ≥ 17 * t ^ 2 := by wr_nlinarith
        have h4 : t ^ 4 ≥ 17 * t ^ 3 := by wr_nlinarith
        have hexp : (t + 1) ^ 4 = t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 := by ring
        rw [show k + 2 = t + 1 by wr_omega, hexp]
        wr_nlinarith
      calc (k + 1 + 1) ^ 4 = (k + 2) ^ 4 := by ring
        _ ≤ 2 * (k + 1) ^ 4 := h1
        _ ≤ 2 * (256 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 256 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring

/-- `leanHeightLimitLin M k n` is bounded linearly in `n` (with a computable `(M, k)` factor),
guaranteeing `heightL` fits in linear word size even when `maxOps = 0`. -/
theorem leanHeightLimitLin_le_linear (M k n : ℕ) :
    let P := 20 * leanRefinePotConst M k (leanSmallClosureC k)
    let S0 := 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) + 4
    leanHeightLimitLin M k n ≤
      leanShrinkThreshLin M k n + (P * (Nat.log 2 S0 + 2)) ^ 4 * 256 * (n + 1) + P * (Nat.log 2 S0 + 2) * (n + 1) + 16 := by
  wr_set P := 20 * leanRefinePotConst M k (leanSmallClosureC k)
  wr_set S0 := 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) + 4
  unfold leanHeightLimitLin
  dsimp only
  wr_set c := leanHeightStepCLin M k n
  wr_set N := leanShrinkThreshLin M k n
  wr_set a := heightSeqLen c N
  have hc2 : 2 ≤ c := le_max_left 2 _
  have hP1 : 1 ≤ P := by
    have := one_le_leanRefinePotConst M k (leanSmallClosureC k); wr_omega
  have hS0 : 1 ≤ S0 := by wr_omega
  have hN_le : N ≤ S0 * (n + 1) := by
    unfold N leanShrinkThreshLin S0
    have : 4 ≤ 4 * (n + 1) := by wr_omega
    wr_nlinarith
  have hc_eq : c = P * (Nat.log 2 N + 1) := by
    unfold c leanHeightStepCLin
    have hge : 2 ≤ P * (Nat.log 2 N + 1) := by
      have := one_le_leanRefinePotConst M k (leanSmallClosureC k)
      change 2 ≤ 20 * leanRefinePotConst M k (leanSmallClosureC k) * (Nat.log 2 N + 1)
      wr_nlinarith
    exact max_eq_right hge
  have ha_spec := heightSeqLen_spec (c := c) (N := N) hc2
  clear_value P S0 c N
  have hlogN : Nat.log 2 N + 1 ≤ (Nat.log 2 S0 + 2) * (Nat.log 2 (n + 1) + 1) := by
    have h1 : Nat.log 2 N ≤ Nat.log 2 (S0 * (n + 1)) := Nat.log_mono_right hN_le
    have h2 : Nat.log 2 (S0 * (n + 1)) ≤ Nat.log 2 S0 + Nat.log 2 (n + 1) + 1 := by
      have hpow1 : S0 < 2 ^ (Nat.log 2 S0 + 1) := Nat.lt_pow_succ_log_self (by decide) S0
      have hpow2 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 1)
      have hmul : S0 * (n + 1) < 2 ^ (Nat.log 2 S0 + Nat.log 2 (n + 1) + 2) := by
        rw [show Nat.log 2 S0 + Nat.log 2 (n + 1) + 2 = (Nat.log 2 S0 + 1) + (Nat.log 2 (n + 1) + 1) by wr_omega,
          Nat.pow_add]
        exact Nat.mul_lt_mul'' hpow1 hpow2
      have hlt : Nat.log 2 (S0 * (n + 1)) < Nat.log 2 S0 + Nat.log 2 (n + 1) + 2 :=
        (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr hmul
      wr_omega
    have : Nat.log 2 S0 + Nat.log 2 (n + 1) + 2 ≤ (Nat.log 2 S0 + 2) * (Nat.log 2 (n + 1) + 1) := by
      wr_nlinarith
    wr_omega
  have hc_le : c ≤ P * (Nat.log 2 S0 + 2) * (Nat.log 2 (n + 1) + 1) := by
    rw [hc_eq, Nat.mul_assoc]; exact Nat.mul_le_mul_left P hlogN
  have hc4_le : c ^ 4 ≤ (P * (Nat.log 2 S0 + 2)) ^ 4 * 256 * (n + 1) := by
    have h1 := Nat.pow_le_pow_left hc_le 4
    rw [Nat.mul_pow] at h1
    have h2' : (Nat.log 2 (n + 1) + 1) ^ 4 ≤ 256 * (n + 1) := by
      have hpow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      exact le_trans (pow4_le_256_pow2 (Nat.log 2 (n + 1))) (Nat.mul_le_mul_left 256 hpow)
    calc c ^ 4 ≤ (P * (Nat.log 2 S0 + 2)) ^ 4 * (Nat.log 2 (n + 1) + 1) ^ 4 := h1
      _ ≤ (P * (Nat.log 2 S0 + 2)) ^ 4 * (256 * (n + 1)) := Nat.mul_le_mul_left _ h2'
      _ = (P * (Nat.log 2 S0 + 2)) ^ 4 * 256 * (n + 1) := by ring
  have hc1_le : c + 1 ≤ P * (Nat.log 2 S0 + 2) * (n + 1) + 16 := by
    have hlog_le : Nat.log 2 (n + 1) + 1 ≤ n + 1 := by
      have h1 : Nat.log 2 (n + 1) < 2 ^ Nat.log 2 (n + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      wr_omega
    have := Nat.mul_le_mul_left (P * (Nat.log 2 S0 + 2)) hlog_le
    wr_omega
  have hseq_le : seqH c a 1 ≤ N + (P * (Nat.log 2 S0 + 2)) ^ 4 * 256 * (n + 1) := by
    unfold seqH
    have hexp : a + 2 - 1 = a + 1 := by wr_omega
    rw [hexp]
    by_cases ha4 : 4 ≤ a
    · obtain ⟨_, _, hmin⟩ := ha_spec
      have hlt : c ^ triNum (a - 1) < N := hmin (a - 1) (by wr_omega) (by wr_omega)
      have hpow : c ^ (a + 1) ≤ c ^ triNum (a - 1) :=
        Nat.pow_le_pow_right (by wr_omega) (succ_le_triNum_pred ha4)
      wr_omega
    · have ha3 : a + 1 ≤ 4 := by wr_omega
      have hpow : c ^ (a + 1) ≤ c ^ 4 := Nat.pow_le_pow_right (by wr_omega) ha3
      wr_omega
  apply max_le <;> wr_omega

end DynInitBounds

/-! ## Section 2: Heap-Indexed Empty-Graph Annotated Tree Decomposition (`emptyHeapAT`) -/

section EmptyHeapAT

/-- Complete binary heap rooted tree on `Fin (max n 1)`: root is `0`, and `parent(i) = (i - 1) / 2`
for `i > 0`. Matches `tdInitEmptyTree` (`WramDynamicTD.lean`). -/
def emptyHeapTree (n : ℕ) : RootedTree (Fin (max n 1)) where
  root := ⟨0, by wr_omega⟩
  parent := fun i =>
    if h : i.1 = 0 then none
    else some ⟨(i.1 - 1) / 2, by wr_omega⟩
  parent_root := by simp
  reaches_root := by
    intro ⟨i, hi⟩
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h0 : i = 0
      · subst h0; exact ⟨0, rfl⟩
      · have hlt : (i - 1) / 2 < i := by wr_omega
        obtain ⟨k, hk⟩ := ih ((i - 1) / 2) hlt (by wr_omega)
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simpa [parentStep, h0] using hk

lemma emptyHeapTree_children (n : ℕ) (i : Fin (max n 1)) :
    (emptyHeapTree n).children i =
      (if h1 : 2 * i.1 + 1 < max n 1 then {⟨2 * i.1 + 1, h1⟩} else ∅) ∪
      (if h2 : 2 * i.1 + 2 < max n 1 then {⟨2 * i.1 + 2, h2⟩} else ∅) := by
  ext ⟨j, hj⟩
  rw [(emptyHeapTree n).mem_children_iff]
  simp only [emptyHeapTree, Finset.mem_union]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceDIte, reduceCtorEq, false_iff]
    split_ifs <;> simp [Fin.ext_iff]
  · simp only [hj0, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
    split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> wr_omega

lemma emptyHeapTree_isBinary (n : ℕ) : (emptyHeapTree n).IsBinary := by
  intro i
  rw [emptyHeapTree_children]
  have h1 : (if h : 2 * i.1 + 1 < max n 1 then ({⟨2 * i.1 + 1, h⟩} : Finset (Fin (max n 1))) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have h2 : (if h : 2 * i.1 + 2 < max n 1 then ({⟨2 * i.1 + 2, h⟩} : Finset (Fin (max n 1))) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  exact le_trans (Finset.card_union_le _ _) (by wr_omega)

lemma emptyHeapTree_height (n : ℕ) (i : Fin (max n 1)) :
    (emptyHeapTree n).height i = heapHeight (max n 1) i.1 := by
  rcases i with ⟨i, hi⟩
  induction d : max n 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    have hch := emptyHeapTree_children n ⟨i, hi⟩
    rw [heapHeight]
    simp only [hi, ↓reduceDIte]
    by_cases h1 : 2 * i + 1 < max n 1
    · by_cases h2 : 2 * i + 2 < max n 1
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hch ⊢
        have hne : ((emptyHeapTree n).children ⟨i, hi⟩).Nonempty := by
          rw [hch]; exact ⟨⟨2 * i + 1, h1⟩, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
        rw [(emptyHeapTree n).height_eq_succ_sup_children hne, hch, Finset.sup_union,
          Finset.sup_singleton, Finset.sup_singleton]
        rw [ih (max n 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) h1 rfl,
          ih (max n 1 - (2 * i + 2)) (by wr_omega) (2 * i + 2) h2 rfl]
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Finset.union_empty] at hch ⊢
        have hne : ((emptyHeapTree n).children ⟨i, hi⟩).Nonempty := by
          rw [hch]; exact ⟨⟨2 * i + 1, h1⟩, Finset.mem_singleton_self _⟩
        rw [(emptyHeapTree n).height_eq_succ_sup_children hne, hch, Finset.sup_singleton,
          ih (max n 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) h1 rfl]
        simp
    · have h2 : ¬ 2 * i + 2 < max n 1 := by wr_omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Finset.union_empty] at hch ⊢
      rw [(emptyHeapTree n).height_leaf hch]
      simp

lemma emptyHeapTree_subtree_image (n : ℕ) (i : Fin (max n 1)) :
    ((emptyHeapTree n).subtree i).image Fin.val = heapNodes (max n 1) i.1 := by
  rcases i with ⟨i, hi⟩
  induction d : max n 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    have hch := emptyHeapTree_children n ⟨i, hi⟩
    rw [(emptyHeapTree n).subtree_eq_insert_biUnion_children, heapNodes]
    simp only [hi, ↓reduceDIte, Finset.image_insert]
    congr 1
    rw [hch]
    by_cases h1 : 2 * i + 1 < max n 1
    · by_cases h2 : 2 * i + 2 < max n 1
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        rw [Finset.union_biUnion, Finset.singleton_biUnion, Finset.singleton_biUnion, Finset.image_union,
          ih (max n 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) h1 rfl,
          ih (max n 1 - (2 * i + 2)) (by wr_omega) (2 * i + 2) h2 rfl]
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Finset.union_empty]
        rw [Finset.singleton_biUnion]
        exact ih (max n 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) h1 rfl
    · have h2 : ¬ 2 * i + 2 < max n 1 := by wr_omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Finset.union_empty, Finset.biUnion_empty,
        Finset.image_empty]

lemma emptyHeapTree_size (n : ℕ) (i : Fin (max n 1)) :
    (emptyHeapTree n).size i = heapSize (max n 1) i.1 := by
  unfold RootedTree.size
  rw [heapSize_eq_card, ← emptyHeapTree_subtree_image n i,
    Finset.card_image_of_injective _ Fin.val_injective]

/-- Heap-indexed empty-graph annotated binary tree decomposition on `Fin (max n 1)`:
if `n = 0`, single empty bag `{0 ↦ ∅}`; if `n > 0`, singleton bag `{i ↦ {i}}`; all edges empty. -/
def emptyHeapAT (n : ℕ) : AnnotatedTD (Fin (max n 1)) where
  tree := emptyHeapTree n
  bag := fun i => if n = 0 then ∅ else {i.1}
  edges := fun _ => ∅

lemma emptyHeapAT_isRootedTD {numColors : ℕ} (n : ℕ) :
    (emptyHeapAT n).toRootedTD.IsRootedTD (ColoredGraph.empty numColors n).adj (Finset.range n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hx
    dsimp only [emptyHeapAT] at hx
    by_cases hn : n = 0
    · simp [hn] at hx
    · simp only [hn, ↓reduceIte, Finset.mem_singleton] at hx
      subst hx; exact Finset.mem_range.mpr (by wr_omega)
  · intro v hv
    have hv' : v < n := Finset.mem_range.mp hv
    have hn : n ≠ 0 := by wr_omega
    refine ⟨⟨v, by wr_omega⟩, ?_⟩
    simp [emptyHeapAT, hn]
  · intro u _ v _ hadj
    simp [ColoredGraph.empty, ColoredGraph.adj] at hadj
  · intro v hv
    have hv' : v < n := Finset.mem_range.mp hv
    have hn : n ≠ 0 := by wr_omega
    have : Nonempty {t : Fin (max n 1) | v ∈ (emptyHeapAT n).bag t} :=
      ⟨⟨⟨v, by wr_omega⟩, by simp [emptyHeapAT, hn]⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a.1 = ⟨v, by wr_omega⟩ := by
      have h := a.2; simp only [Set.mem_ofPred_eq, emptyHeapAT, hn, ↓reduceIte, Finset.mem_singleton] at h
      exact Fin.ext h.symm
    have hb : b.1 = ⟨v, by wr_omega⟩ := by
      have h := b.2; simp only [Set.mem_ofPred_eq, emptyHeapAT, hn, ↓reduceIte, Finset.mem_singleton] at h
      exact Fin.ext h.symm
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab; exact SimpleGraph.Reachable.refl _

lemma emptyHeapAT_isAnnotatedTD {numColors : ℕ} (n : ℕ) :
    (emptyHeapAT n).IsAnnotatedTD (ColoredGraph.empty numColors n).adj (Finset.range n) := by
  refine ⟨emptyHeapAT_isRootedTD n, fun t e => ?_⟩
  simp [emptyHeapAT, ColoredGraph.empty, ColoredGraph.adj]

lemma emptyHeapAT_width (k n : ℕ) :
    (emptyHeapAT n).toRootedTD.WidthAtMost (leanDynWidth k) := by
  intro i
  dsimp only [emptyHeapAT, leanDynWidth]
  split_ifs <;> simp

lemma emptyHeapAT_adhesion (n : ℕ) (i : Fin (max n 1)) :
    (emptyHeapAT n).adhesion i = ∅ := by
  unfold RootedTD.adhesion
  rcases i with ⟨i, hi⟩
  by_cases h0 : i = 0
  · subst h0; simp [emptyHeapAT, emptyHeapTree]
  · simp only [emptyHeapAT, emptyHeapTree, h0, ↓reduceDIte]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h2⟩; wr_omega

lemma emptyHeapAT_component_card (n : ℕ) (i : Fin (max n 1)) :
    ((emptyHeapAT n).component i).card = heapCmp n (max n 1) i.1 := by
  unfold RootedTD.component RootedTD.bags
  rw [emptyHeapAT_adhesion, Finset.sdiff_empty]
  by_cases hn : n = 0
  · change (((emptyHeapTree n).subtree i).biUnion fun t => if n = 0 then ∅ else {t.1}).card = _
    simp only [hn, ↓reduceIte, heapCmp]
    rw [Finset.card_eq_zero]; ext x; simp
  · have hbi : ((emptyHeapTree n).subtree i).biUnion (fun t => ({t.1} : Finset ℕ)) =
        ((emptyHeapTree n).subtree i).image Fin.val := by
      ext x; simp [eq_comm]
    change (((emptyHeapTree n).subtree i).biUnion fun t => if n = 0 then ∅ else {t.1}).card = _
    simp only [hn, ↓reduceIte, heapCmp]
    rw [hbi, emptyHeapTree_subtree_image, heapSize_eq_card]

lemma emptyHeapAT_topNode {numColors : ℕ} (n : ℕ) {u : ℕ} (hu : u < n) :
    (emptyHeapAT n).toRootedTD.topNode (emptyHeapAT_isRootedTD (numColors := numColors) n)
      (Finset.mem_range.mpr hu) = ⟨u, by wr_omega⟩ := by
  have hn : n ≠ 0 := by wr_omega
  have huniq : ∀ t : Fin (max n 1), u ∈ (emptyHeapAT n).bag t → t = ⟨u, by wr_omega⟩ := by
    intro t ht
    simp only [emptyHeapAT, hn, ↓reduceIte, Finset.mem_singleton] at ht
    exact Fin.ext ht.symm
  exact huniq _ ((emptyHeapAT n).toRootedTD.topNode_mem_bag
    (emptyHeapAT_isRootedTD (numColors := numColors) n) (Finset.mem_range.mpr hu))

lemma emptyHeapAT_m_lt_shrinkT {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    max n 1 < leanShrinkThreshLin M k n := by
  unfold leanShrinkThreshLin
  have hg : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
  have hprod : 36 * (n + 1) ≤ 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) := by
    have h1 : 1 ≤ M * gFun (leanDynWidth k) (leanDynWidth k + 1) := Nat.mul_pos hM hg
    calc 36 * (n + 1) = 36 * 1 * (n + 1) := by ring
      _ ≤ 36 * (M * gFun (leanDynWidth k) (leanDynWidth k + 1)) * (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 h1)
      _ = 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) := by ring
  wr_omega

lemma heapHeight_le_log_succ (m i : ℕ) (hi : i < m) :
    heapHeight m i ≤ Nat.log 2 m + 1 - heapDep i := by
  induction d : m - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [heapHeight]
    simp only [hi, ↓reduceDIte]
    have hdep_le : heapDep i ≤ Nat.log 2 m := by
      rw [heapDep_eq_log]; exact Nat.log_mono_right hi
    have hchild : ∀ c, (c = 2 * i + 1 ∨ c = 2 * i + 2) →
        (if c < m then heapHeight m c else 0) ≤ Nat.log 2 m - heapDep i := by
      intro c hc
      by_cases hcm : c < m
      · simp only [hcm, ↓reduceIte]
        have hrec := ih (m - c) (by wr_omega) c hcm rfl
        have hpar : (c - 1) / 2 = i := by wr_omega
        have hdepc : heapDep c = heapDep i + 1 := by
          rw [heapDep_succ c (by wr_omega), hpar]
        rw [hdepc] at hrec; wr_omega
      · simp [hcm]
    have h1 := hchild (2 * i + 1) (Or.inl rfl)
    have h2 := hchild (2 * i + 2) (Or.inr rfl)
    wr_omega

lemma emptyHeapAT_height_lt_limit {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    (emptyHeapAT n).tree.height (emptyHeapAT n).tree.root < leanHeightLimitLin M k n := by
  change (emptyHeapTree n).height ⟨0, by wr_omega⟩ < leanHeightLimitLin M k n
  rw [emptyHeapTree_height]
  dsimp only
  have h1 := heapHeight_le_log_succ (max n 1) 0 (by wr_omega)
  rw [heapDep_zero, Nat.sub_zero] at h1
  have hm_lt := emptyHeapAT_m_lt_shrinkT hM k n
  have hlog : Nat.log 2 (max n 1) ≤ Nat.log 2 (leanShrinkThreshLin M k n) :=
    Nat.log_mono_right (le_of_lt hm_lt)
  have hc_ge : Nat.log 2 (leanShrinkThreshLin M k n) + 1 < leanHeightStepCLin M k n + 1 := by
    unfold leanHeightStepCLin
    have hp := one_le_leanRefinePotConst M k (leanSmallClosureC k)
    have h20 : 20 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) ≤
        20 * leanRefinePotConst M k (leanSmallClosureC k) * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 hp)
    have hle := le_max_right 2
      (20 * leanRefinePotConst M k (leanSmallClosureC k) * (Nat.log 2 (leanShrinkThreshLin M k n) + 1))
    wr_omega
  have hlim : leanHeightStepCLin M k n + 1 ≤ leanHeightLimitLin M k n := le_max_right _ _
  wr_omega

/-- Elementary geometric-weighted sum bound: `∑_{d=0}^D 2^d * (D + 1 - d) ≤ 4 * 2^D`. -/
private lemma sum_pow2_mul_sub_le (D : ℕ) :
    (Finset.range (D + 1)).sum (fun d => 2 ^ d * (D + 1 - d)) + (D + 3) = 2 ^ (D + 2) := by
  induction D with
  | zero => decide
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (Finset.range (D + 1)).sum (fun d => 2 ^ d * (D + 1 + 1 - d)) =
        (Finset.range (D + 1)).sum (fun d => 2 ^ d * (D + 1 - d)) +
        (Finset.range (D + 1)).sum (fun d => 2 ^ d) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d hd
      have hdl : d < D + 1 := Finset.mem_range.mp hd
      have hsub : D + 1 + 1 - d = (D + 1 - d) + 1 := by wr_omega
      rw [hsub, Nat.mul_add, Nat.mul_one]
    have hgeom : (Finset.range (D + 1)).sum (fun d => 2 ^ d) + 1 = 2 ^ (D + 1) := by
      clear ih hsplit
      induction D with
      | zero => decide
      | succ k ihk => rw [Finset.sum_range_succ, Nat.pow_succ]; wr_omega
    rw [hsplit]
    have hlast : D + 1 + 1 - (D + 1) = 1 := by wr_omega
    rw [hlast, Nat.mul_one]
    have hpow2 : 2 ^ (D + 1 + 2) = 2 * 2 ^ (D + 2) := by rw [show D + 1 + 2 = (D + 2) + 1 by wr_omega, Nat.pow_succ]; ring
    have hpow1 : 2 ^ (D + 2) = 2 * 2 ^ (D + 1) := by rw [Nat.pow_succ]; ring
    wr_omega

/-- Initial potential of `emptyHeapAT n` is linear in `n`: `≤ 4 * gFun (leanDynWidth k) 1 * (n + 1)`. -/
theorem emptyHeapAT_potential_le (k n : ℕ) :
    tdPotential (leanDynWidth k) (emptyHeapAT n).toRootedTD ≤
      4 * gFun (leanDynWidth k) 1 * (n + 1) := by
  unfold tdPotential
  wr_set m := max n 1
  wr_set D := Nat.log 2 m
  have hm_pos : 1 ≤ m := le_max_right n 1
  have hbag_le : ∀ i : Fin m, gFun (leanDynWidth k) ((emptyHeapAT n).bag i).card ≤
      gFun (leanDynWidth k) 1 := fun i => by
    apply gFun_mono
    dsimp only [emptyHeapAT]
    split_ifs <;> simp
  have hsum_le : (Finset.univ : Finset (Fin m)).sum
      (fun i => gFun (leanDynWidth k) ((emptyHeapAT n).bag i).card * (emptyHeapAT n).tree.height i) ≤
      gFun (leanDynWidth k) 1 * (Finset.range m).sum (fun i => D + 1 - Nat.log 2 (i + 1)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i _
    rw [show (emptyHeapAT n).tree.height i = heapHeight m i.1 from emptyHeapTree_height n i]
    have hh := heapHeight_le_log_succ m i.1 i.2
    rw [heapDep_eq_log] at hh
    exact Nat.mul_le_mul (hbag_le i) hh
  have hfib : (Finset.range m).sum (fun i => D + 1 - Nat.log 2 (i + 1)) ≤ 4 * m := by
    have hmaps : ∀ i ∈ Finset.range m, Nat.log 2 (i + 1) ∈ Finset.range (D + 1) := fun i hi => by
      have him : i < m := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right him))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ d ∈ Finset.range (D + 1),
        ((Finset.range m).filter fun i => Nat.log 2 (i + 1) = d).sum
          (fun i => D + 1 - Nat.log 2 (i + 1)) ≤ 2 ^ d * (D + 1 - d) := by
      intro d _
      have hcongr : ((Finset.range m).filter fun i => Nat.log 2 (i + 1) = d).sum
          (fun i => D + 1 - Nat.log 2 (i + 1)) =
          ((Finset.range m).filter fun i => Nat.log 2 (i + 1) = d).card * (D + 1 - d) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl; intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr]
      apply Nat.mul_le_mul_right
      have hsub : ((Finset.range m).filter fun i => Nat.log 2 (i + 1) = d) ⊆
          Finset.Ico (2 ^ d - 1) (2 ^ (d + 1) - 1) := by
        intro i hi
        have hlog : Nat.log 2 (i + 1) = d := (Finset.mem_filter.mp hi).2
        have hlo : 2 ^ d ≤ i + 1 := hlog ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)
        have hhi : i + 1 < 2 ^ (d + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) (i + 1)
        exact Finset.mem_Ico.mpr ⟨by wr_omega, by wr_omega⟩
      have hcard_ico : (Finset.Ico (2 ^ d - 1) (2 ^ (d + 1) - 1)).card = 2 ^ d := by
        rw [Nat.card_Ico, Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        wr_omega
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_ico)
    have hsum_d := Finset.sum_le_sum hterm
    have hgeo := sum_pow2_mul_sub_le D
    have hpowD : 2 ^ D ≤ m := Nat.pow_log_le_self 2 (by wr_omega)
    have hpow2 : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [Nat.pow_add]; ring
    wr_omega
  have hm_le : m ≤ n + 1 := by wr_omega
  calc tdPotential (leanDynWidth k) (emptyHeapAT n).toRootedTD
      ≤ gFun (leanDynWidth k) 1 * (Finset.range m).sum (fun i => D + 1 - Nat.log 2 (i + 1)) := hsum_le
    _ ≤ gFun (leanDynWidth k) 1 * (4 * (n + 1)) := Nat.mul_le_mul_left _ (by wr_omega)
    _ = 4 * gFun (leanDynWidth k) 1 * (n + 1) := by ring

end EmptyHeapAT

/-! ## Section 3: Generic Automaton `ExtraPre` and Rebuild Bridges for Any Binary `AnnotatedTD` -/

section GenericRebuildBridges

/-- In any valid `AnnotatedTD`, no edge annotated at node `x` has both endpoints in `adhesion x`. -/
lemma annotatedTD_edges_not_both_adhesion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) (x : V)
    {u v : ℕ} (hu : u ∈ AT.adhesion x) (hv : v ∈ AT.adhesion x) :
    ¬ (bagFinGraph (AT.bag x) (AT.edges x)).toSimpleGraph.Adj u v := by
  intro hadj
  have hmem := (Finset.mem_filter.mp hadj.2.2.2).1
  obtain ⟨hD, hedge⟩ := hAT
  obtain ⟨a, ha, b, hb, ha', hb', _, heq, htop⟩ := (hedge x s(u, v)).mp hmem
  cases hp : AT.tree.parent x with
  | none =>
    simp [RootedTD.adhesion, hp] at hu
  | some p =>
    simp only [RootedTD.adhesion, hp, Finset.mem_inter] at hu hv
    have hu_p : u ∈ AT.bag p := hu.2
    have hv_p : v ∈ AT.bag p := hv.2
    have hdp : AT.tree.depth x = AT.tree.depth p + 1 := AT.tree.depth_eq_succ_of_parent hp
    have hab_p : a ∈ AT.bag p ∧ b ∈ AT.bag p := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu_p, hv_p⟩
      · exact ⟨hv_p, hu_p⟩
    have hda := AT.toRootedTD.topNode_depth_le hD ha' hab_p.1
    have hdb := AT.toRootedTD.topNode_depth_le hD hb' hab_p.2
    have hdx : AT.tree.depth (AT.toRootedTD.topEdgeNode hD ha' hb') ≤ AT.tree.depth p := by
      unfold RootedTD.topEdgeNode
      split_ifs <;> wr_omega
    rw [htop] at hdx
    wr_omega

/-- Depth sum of any representative in `reps c (BT.inducedBG hBT y) ...` is bounded by
`c * BT.tree.height y`. -/
lemma reps_depth_le_mul_height {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℕ} {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (y : V) {q : ℕ × FinGraph}
    (hq : q ∈ reps c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y)) :
    q.1 ≤ c * BT.tree.height y := by
  rcases q with ⟨p, H⟩
  obtain ⟨Y, ⟨_, hYc, _⟩, rfl, _⟩ := mem_reps_iff.mp hq
  unfold bDepthSum
  calc Y.sum (fun u => bDepthFun (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) u)
      ≤ Y.sum (fun _ => BT.tree.height y) := by
        apply Finset.sum_le_sum; intro u _
        unfold bDepthFun
        split_ifs with hu
        · wr_set t := (BT.inducedSubTD y).toRootedTD.topNode _ hu
          have hd_eq := subtreeRootedTree_depth BT.tree y t
          have hsub : t.1 ∈ BT.tree.subtree y := t.2
          have hle : BT.tree.depth t.1 - BT.tree.depth y + 1 ≤ BT.tree.height y :=
            Finset.le_sup (f := fun w => BT.tree.depth w - BT.tree.depth y + 1) hsub
          change (BoundariedTD.subtreeRootedTree BT.tree y).depth t ≤ BT.tree.height y
          wr_omega
        · exact Nat.zero_le _
    _ = Y.card * BT.tree.height y := by simp
    _ ≤ c * BT.tree.height y := Nat.mul_le_mul_right _ hYc

/-- Every representative in `reps c (BT.inducedBG hBT y)` has its interior `H.verts \ bAdhesion y`
contained in `BT.bComponent y`. -/
lemma reps_sdiff_subset_bComponent {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℕ} {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (y : V) {q : ℕ × FinGraph}
    (hq : q ∈ reps c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y)) :
    q.2.verts \ BT.bAdhesion y ⊆ BT.bComponent y := by
  rcases q with ⟨p, H⟩
  obtain ⟨Y, ⟨hY, _, _⟩, _, rfl⟩ := mem_reps_iff.mp hq
  have hbnd : (BT.inducedBG hBT y).bnd = BT.bAdhesion y := rfl
  have hsd : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
      (Y ∪ (BT.inducedBG hBT y).bnd)).verts \ BT.bAdhesion y = Y := by
    rw [← hbnd]
    exact Finset.union_sdiff_cancel_right
      (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hY hu)).2)
  rw [hsd]
  intro u hu
  have h1 := hY hu
  simp only [BoundariedTD.inducedBG, Finset.mem_sdiff] at h1
  exact Finset.mem_sdiff.mpr h1

/-- Disjointness of a child's `bComponent` from its parent's bag in any `BoundariedTD`. -/
lemma bComponent_child_disjoint_parent_bag {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    {x y : V} (hy : y ∈ BT.tree.children x) :
    Disjoint (BT.bComponent y) (BT.bag x) := by
  rw [Finset.disjoint_left]
  intro u huy hux
  have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy
  obtain ⟨hu_sub, hu_not_adh⟩ := Finset.mem_sdiff.mp huy
  obtain ⟨w, hw_sub, huw⟩ := (BT.mem_bags_iff).mp hu_sub
  have hu_VG : u ∈ BG.verts := hBT.1.1.1 x hux
  have hanc_yw : BT.tree.Ancestor y w := (BT.tree.mem_subtree_iff).mp hw_sub
  have hanc_xy : BT.tree.Ancestor x y := BT.tree.ancestor_of_parent hpy
  have hanc_top_x : BT.tree.Ancestor (BT.toRootedTD.topNode hBT.1.1 hu_VG) x :=
    BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hu_VG hux
  have huy_bag : u ∈ BT.bag y := BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hBT.1.1 hu_VG
    (BT.tree.ancestor_trans hanc_top_x hanc_xy) hanc_yw huw
  have hu_adh : u ∈ BT.bAdhesion y := by
    unfold BoundariedTD.bAdhesion; rw [hpy]; exact Finset.mem_inter.mpr ⟨huy_bag, hux⟩
  exact hu_not_adh hu_adh

/-- Disjointness of `bComponent`s of two distinct children of `x` in any `BoundariedTD`. -/
lemma bComponent_children_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    {x y z : V} (hy : y ∈ BT.tree.children x) (hz : z ∈ BT.tree.children x) (hne : y ≠ z) :
    Disjoint (BT.bComponent y) (BT.bComponent z) := by
  rw [Finset.disjoint_left]
  intro u huy huz
  have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy
  have hpz : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz
  obtain ⟨hu_suby, hu_not_adhy⟩ := Finset.mem_sdiff.mp huy
  obtain ⟨hu_subz, _⟩ := Finset.mem_sdiff.mp huz
  obtain ⟨wy, hwy_sub, huwy⟩ := (BT.mem_bags_iff).mp hu_suby
  obtain ⟨wz, hwz_sub, huwz⟩ := (BT.mem_bags_iff).mp hu_subz
  have hu_VG : u ∈ BG.verts := hBT.1.1.1 wy huwy
  have hanc_y : BT.tree.Ancestor y wy := (BT.tree.mem_subtree_iff).mp hwy_sub
  have hanc_z : BT.tree.Ancestor z wz := (BT.tree.mem_subtree_iff).mp hwz_sub
  wr_set t := BT.toRootedTD.topNode hBT.1.1 hu_VG
  have ht_wy : BT.tree.Ancestor t wy := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hu_VG huwy
  have ht_wz : BT.tree.Ancestor t wz := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hu_VG huwz
  -- If `t` were in `subtree y`, then `y` is an ancestor of `t` and thus of `wz`, impossible since `y ≠ z`.
  have ht_not_y : ¬ BT.tree.Ancestor y t := by
    intro hyt
    have hy_wz : BT.tree.Ancestor y wz := BT.tree.ancestor_trans hyt ht_wz
    rcases BT.tree.ancestor_total hy_wz hanc_z with hyz | hzy
    · have hdx : BT.tree.depth y = BT.tree.depth x + 1 := BT.tree.depth_eq_succ_of_parent hpy
      have hdz : BT.tree.depth z = BT.tree.depth x + 1 := BT.tree.depth_eq_succ_of_parent hpz
      exact hne (BT.tree.eq_of_ancestor_of_depth_eq hyz (by wr_omega))
    · have hdx : BT.tree.depth y = BT.tree.depth x + 1 := BT.tree.depth_eq_succ_of_parent hpy
      have hdz : BT.tree.depth z = BT.tree.depth x + 1 := BT.tree.depth_eq_succ_of_parent hpz
      exact hne (BT.tree.eq_of_ancestor_of_depth_eq hzy (by wr_omega)).symm
  have ht_y : BT.tree.Ancestor t y := by
    rcases BT.tree.ancestor_total ht_wy hanc_y with h1 | h2
    · exact h1
    · exact absurd h2 ht_not_y
  have ht_ne_y : t ≠ y := fun h => ht_not_y (h ▸ BT.tree.ancestor_refl y)
  have ht_x : BT.tree.Ancestor t x := BT.tree.ancestor_parent_of_ne ht_y ht_ne_y hpy
  have hux : u ∈ BT.bag x :=
    BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hBT.1.1 hu_VG ht_x
      (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpy) hanc_y) huwy
  exact Finset.disjoint_left.mp (bComponent_child_disjoint_parent_bag hBT hy) huy hux

/-- Generic `clAutExtraPre` theorem for any node `x` of any binary `AnnotatedTD`! -/
theorem clAutExtraPre_of_annotatedTD {V : Type*} [Fintype V] [DecidableEq V]
    {c ell n ws : ℕ} {G : SimpleGraph ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) (hbin : AT.tree.IsBinary)
    (x : V) (d : TDAutEvalIn ClosureState)
    (hS : d.S = clStateRowWords c ell)
    (hscr : d.scrWords = clAutWrapScrWords c ell)
    (hell : d.ell = ell)
    (hHB : d.HB = bagFinGraph (AT.bag x) (AT.edges x))
    (hX : d.X = AT.adhesion x)
    (hws_c : 2 * c * (AT.tree.height x + 1) < 2 ^ ws)
    (hws_scr : d.S + d.scrWords + 64 < 2 ^ ws)
    (_hleaf : d.arity = 0 → AT.tree.children x = ∅)
    (hunary : d.arity = 1 → ∃ y : V, y ∈ AT.tree.children x ∧ d.Y_adh = AT.adhesion y ∧
      d.qy = (closureAutomaton c ell).run (closureAutomaton_isSymmetric c ell)
        (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin y)
    (hbinary : d.arity = 2 → ∃ y z : V, y ≠ z ∧ y ∈ AT.tree.children x ∧ z ∈ AT.tree.children x ∧
      d.Y_adh = AT.adhesion y ∧ d.Z_adh = AT.adhesion z ∧
      d.qy = (closureAutomaton c ell).run (closureAutomaton_isSymmetric c ell)
        (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin y ∧
      d.qz = (closureAutomaton c ell).run (closureAutomaton_isSymmetric c ell)
        (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin z)
    (har_le : d.arity ≤ 2) :
    clAutExtraPre c ws d := by
  let BG : BoundariedGraph :=
    ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let BT := BoundariedTD.ofAnnotatedTD AT
  have hBT : BT.IsBoundariedTD BG := ⟨hAT, Finset.empty_subset _, rfl⟩
  have hXB : d.X ⊆ d.HB.verts := by rw [hX, hHB]; exact AT.adhesion_subset_bag x
  have hcand : CandUniqOnClass d.X (clTargetCands d.arity c d.HB d.X d.Y_adh d.Z_adh d.qy d.qz) := by
    rcases Nat.lt_or_eq_of_le har_le with hlt | har2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt0 | har1
      · have har0 : d.arity = 0 := by wr_omega
        rw [har0]; unfold clTargetCands
        refine candUniqOnClass_of_disjoint (C_y := ∅) (C_z := ∅)
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hXB
          (fun q hq => by simp at hq; rw [hq]; simp)
          (fun q hq => by simp at hq; rw [hq]; simp)
          (fun q1 h1 q2 h2 _ => by simp at h1 h2; rw [h1, h2])
          (fun q1 h1 q2 h2 _ => by simp at h1 h2; rw [h1, h2])
      · rw [har1]; unfold clTargetCands
        obtain ⟨y, hy, hYadh, hqy⟩ := hunary har1
        have hqy_reps : d.qy = reps c (BT.inducedBG hBT y) (BT.inducedSubTD y)
            (BT.inducedSubTD_isBoundariedTD hBT y) := by
          rw [hqy]; exact lemma_A_4 c ell BT hBT hbin y
        have hYadh' : d.Y_adh = BT.bAdhesion y := by
          rw [hYadh]; unfold BoundariedTD.bAdhesion RootedTD.adhesion BT BoundariedTD.ofAnnotatedTD
          simp only; cases AT.tree.parent y <;> rfl
        have hCyB : Disjoint (BT.bComponent y) d.HB.verts := by
          rw [hHB]; exact bComponent_child_disjoint_parent_bag hBT hy
        refine candUniqOnClass_of_disjoint (C_y := BT.bComponent y) (C_z := ∅)
          hCyB (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _) hXB
          (fun q hq => by rw [hYadh']; exact reps_sdiff_subset_bComponent hBT y (hqy_reps ▸ hq))
          (fun q hq => by simp at hq; rw [hq]; simp)
          (fun q1 h1 q2 h2 heq => reps_uniq_by_sdiff (hqy_reps ▸ h1) (hqy_reps ▸ h2)
            (show q1.2.verts \ BT.bAdhesion y = q2.2.verts \ BT.bAdhesion y by rwa [← hYadh']))
          (fun q1 h1 q2 h2 _ => by simp at h1 h2; rw [h1, h2])
    · rw [har2]; unfold clTargetCands
      obtain ⟨y, z, hne, hy, hz, hYadh, hZadh, hqy, hqz⟩ := hbinary har2
      have hqy_reps : d.qy = reps c (BT.inducedBG hBT y) (BT.inducedSubTD y)
          (BT.inducedSubTD_isBoundariedTD hBT y) := by
        rw [hqy]; exact lemma_A_4 c ell BT hBT hbin y
      have hqz_reps : d.qz = reps c (BT.inducedBG hBT z) (BT.inducedSubTD z)
          (BT.inducedSubTD_isBoundariedTD hBT z) := by
        rw [hqz]; exact lemma_A_4 c ell BT hBT hbin z
      have hYadh' : d.Y_adh = BT.bAdhesion y := by
        rw [hYadh]; unfold BoundariedTD.bAdhesion RootedTD.adhesion BT BoundariedTD.ofAnnotatedTD
        simp only; cases AT.tree.parent y <;> rfl
      have hZadh' : d.Z_adh = BT.bAdhesion z := by
        rw [hZadh]; unfold BoundariedTD.bAdhesion RootedTD.adhesion BT BoundariedTD.ofAnnotatedTD
        simp only; cases AT.tree.parent z <;> rfl
      have hCyB : Disjoint (BT.bComponent y) d.HB.verts := by
        rw [hHB]; exact bComponent_child_disjoint_parent_bag hBT hy
      have hCzB : Disjoint (BT.bComponent z) d.HB.verts := by
        rw [hHB]; exact bComponent_child_disjoint_parent_bag hBT hz
      have hCyCz : Disjoint (BT.bComponent y) (BT.bComponent z) :=
        bComponent_children_disjoint hBT hy hz hne
      refine candUniqOnClass_of_disjoint (C_y := BT.bComponent y) (C_z := BT.bComponent z)
        hCyB hCzB hCyCz hXB
        (fun q hq => by rw [hYadh']; exact reps_sdiff_subset_bComponent hBT y (hqy_reps ▸ hq))
        (fun q hq => by rw [hZadh']; exact reps_sdiff_subset_bComponent hBT z (hqz_reps ▸ hq))
        (fun q1 h1 q2 h2 heq => reps_uniq_by_sdiff (hqy_reps ▸ h1) (hqy_reps ▸ h2)
          (show q1.2.verts \ BT.bAdhesion y = q2.2.verts \ BT.bAdhesion y by rwa [← hYadh']))
        (fun q1 h1 q2 h2 heq => reps_uniq_by_sdiff (hqz_reps ▸ h1) (hqz_reps ▸ h2)
          (show q1.2.verts \ BT.bAdhesion z = q2.2.verts \ BT.bAdhesion z by rwa [← hZadh']))
  have hch_ht : ∀ y ∈ AT.tree.children x, AT.tree.height y ≤ AT.tree.height x := fun y hy => by
    have hle := Finset.le_sup (f := AT.tree.height) hy
    rw [AT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; wr_omega
  refine ⟨by rw [hell]; exact hS, by rw [hell]; exact hscr, hcand,
    fun _ u hu v hv => by rw [hHB]; exact annotatedTD_edges_not_both_adhesion hAT x (hX ▸ hu) (hX ▸ hv),
    fun _ => by wr_nlinarith,
    fun har1 qy hqy => ?_,
    fun har2 qy hqy qz hqz => ?_,
    hws_scr⟩
  · obtain ⟨y, hy, _, hqy_eq⟩ := hunary har1
    have hqy_reps : qy ∈ reps c (BT.inducedBG hBT y) (BT.inducedSubTD y)
        (BT.inducedSubTD_isBoundariedTD hBT y) := by
      rw [← lemma_A_4 c ell BT hBT hbin y, ← hqy_eq]; exact hqy
    have hd : qy.1 ≤ c * AT.tree.height y := reps_depth_le_mul_height hBT y hqy_reps
    have hht := hch_ht y hy
    have : c * AT.tree.height y ≤ c * AT.tree.height x := Nat.mul_le_mul_left c hht
    wr_nlinarith
  · obtain ⟨y, z, _, hy, hz, _, _, hqy_eq, hqz_eq⟩ := hbinary har2
    have hqy_reps : qy ∈ reps c (BT.inducedBG hBT y) (BT.inducedSubTD y)
        (BT.inducedSubTD_isBoundariedTD hBT y) := by
      rw [← lemma_A_4 c ell BT hBT hbin y, ← hqy_eq]; exact hqy
    have hqz_reps : qz ∈ reps c (BT.inducedBG hBT z) (BT.inducedSubTD z)
        (BT.inducedSubTD_isBoundariedTD hBT z) := by
      rw [← lemma_A_4 c ell BT hBT hbin z, ← hqz_eq]; exact hqz
    have hdy : qy.1 ≤ c * AT.tree.height y := reps_depth_le_mul_height hBT y hqy_reps
    have hdz : qz.1 ≤ c * AT.tree.height z := reps_depth_le_mul_height hBT z hqz_reps
    have hhy := hch_ht y hy
    have hhz := hch_ht z hz
    have h1 : c * AT.tree.height y ≤ c * AT.tree.height x := Nat.mul_le_mul_left c hhy
    have h2 : c * AT.tree.height z ≤ c * AT.tree.height x := Nat.mul_le_mul_left c hhz
    wr_nlinarith

/-- Helper: `tdAutEvalResult` agrees with the canonical run `ρ x` of any symmetric `DetTDAutomaton`
whenever `HB = bagFinGraph (AT.bag x) (AT.edges x)`, `X = AT.adhesion x`, and the child adhesions
and states match `AT.tree.children x`! -/
lemma tdAutEvalResult_eq_run {V Q : Type*} [Fintype V] [DecidableEq V]
    {ell n : ℕ} {G : SimpleGraph ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) (hbin : AT.tree.IsBinary)
    (A : ∀ ell' : ℕ, DetTDAutomaton ell' Q) (hsym : (A ell).IsSymmetric)
    (x : V) (d : TDAutEvalIn Q)
    (hell : d.ell = ell)
    (hHB : d.HB = bagFinGraph (AT.bag x) (AT.edges x))
    (hX : d.X = AT.adhesion x)
    (hleaf : d.arity = 0 → AT.tree.children x = ∅)
    (hunary : d.arity = 1 → ∃ y : V, AT.tree.children x = {y} ∧ d.Y_adh = AT.adhesion y ∧
      d.qy = (A ell).run hsym (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin y)
    (hbinary : d.arity = 2 → ∃ y z : V, y ≠ z ∧ AT.tree.children x = {y, z} ∧
      d.Y_adh = AT.adhesion y ∧ d.Z_adh = AT.adhesion z ∧
      d.qy = (A ell).run hsym (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin y ∧
      d.qz = (A ell).run hsym (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin z)
    (har_le : d.arity ≤ 2) :
    tdAutEvalResult A d =
      (A ell).run hsym (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin x := by
  let BG : BoundariedGraph :=
    ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let BT := BoundariedTD.ofAnnotatedTD AT
  have hBT : BT.IsBoundariedTD BG := ⟨hAT, Finset.empty_subset _, rfl⟩
  have hrun := (A ell).run_isRun hsym BT hBT hbin
  have hedge_sub : ∀ e ∈ AT.edges x, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ AT.bag x := by
    intro e he
    obtain ⟨hD, hedge⟩ := hAT
    obtain ⟨u, _, v, _, hu', hv', hadj, rfl, htop⟩ := (hedge x e).mp he
    refine ⟨by simp [hadj.ne], fun w hw => ?_⟩
    have hux : u ∈ AT.bag x := by
      rw [← htop]
      obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u hu' v hv' hadj
      have hatu := AT.toRootedTD.topNode_ancestor_of_mem_bag hD hu' hut
      have hatv := AT.toRootedTD.topNode_ancestor_of_mem_bag hD hv' hvt
      unfold RootedTD.topEdgeNode
      split_ifs with hlt
      · have huv : AT.tree.Ancestor (AT.toRootedTD.topNode hD hu') (AT.toRootedTD.topNode hD hv') := by
          rcases AT.tree.ancestor_total hatu hatv with h | h
          · exact h
          · have := AT.tree.depth_le_of_ancestor h
            rw [AT.tree.eq_of_ancestor_of_depth_eq h (by wr_omega)]; exact AT.tree.ancestor_refl _
        exact AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hu' huv hatv hut
      · exact AT.toRootedTD.topNode_mem_bag hD hu'
    have hvx : v ∈ AT.bag x := by
      rw [← htop]
      obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u hu' v hv' hadj
      have hatu := AT.toRootedTD.topNode_ancestor_of_mem_bag hD hu' hut
      have hatv := AT.toRootedTD.topNode_ancestor_of_mem_bag hD hv' hvt
      unfold RootedTD.topEdgeNode
      split_ifs with hlt
      · exact AT.toRootedTD.topNode_mem_bag hD hv'
      · have hvu : AT.tree.Ancestor (AT.toRootedTD.topNode hD hv') (AT.toRootedTD.topNode hD hu') := by
          rcases AT.tree.ancestor_total hatu hatv with h | h
          · have := AT.tree.depth_le_of_ancestor h
            rw [AT.tree.eq_of_ancestor_of_depth_eq h (by wr_omega)]; exact AT.tree.ancestor_refl _
          · exact h
        exact AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hv' hvu hatu hvt
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  have hHB_verts : d.HB.verts = AT.bag x := by rw [hHB]; rfl
  have hHB_edges : d.HB.edges = AT.edges x := by rw [hHB]; exact bagFinGraph_edges_eq hedge_sub
  have hadh_eq : ∀ u : V, AT.adhesion u = BT.bAdhesion u := fun u => by
    unfold RootedTD.adhesion BoundariedTD.bAdhesion BT BoundariedTD.ofAnnotatedTD
    simp only; cases AT.tree.parent u <;> rfl
  rcases Nat.lt_or_eq_of_le har_le with hlt | har2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt0 | har1
    · have har0 : d.arity = 0 := by wr_omega
      unfold tdAutEvalResult
      simp only [har0, ↓reduceIte]
      rw [hell]
      have hch : BT.tree.children x = ∅ := hleaf har0
      rw [hrun.1 x hch, hHB, hX, hadh_eq x]
      exact congrArg (A ell).init (leafBG_eq_inducedBG hBT hch)
    · unfold tdAutEvalResult
      rw [har1, hell]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      obtain ⟨y, hch, hYadh, hqy⟩ := hunary har1
      rw [hrun.2.1 x y hch, hHB_verts, hHB_edges, hX, hYadh, hqy, hadh_eq x, hadh_eq y]; rfl
  · unfold tdAutEvalResult
    rw [har2, hell]
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    obtain ⟨y, z, hne, hch, hYadh, hZadh, hqy, hqz⟩ := hbinary har2
    rw [hHB_verts, hHB_edges, hX, hYadh, hZadh, hqy, hqz, hadh_eq x, hadh_eq y, hadh_eq z]
    rcases hrun.2.2 x y z hne hch with h1 | h2
    · exact h1.symm
    · rw [hsym] at h2; exact h2.symm

end GenericRebuildBridges

/-! ## Section 4: Empty-TD Initialization Bridge (`emptyHeapAT_coreValid_of_rebuilds`) -/

section EmptyInitBridge

/-- Retired-slot-fixed `par` list after `tdInitEmptyTree` + `fill(pPar + m0, cap - m0, cap)`. -/
def initParListFull (cap n : ℕ) : List ℕ :=
  let m := max n 1
  (List.range cap).map fun i =>
    if i < m then (if i = 0 then cap else (i - 1) / 2) else cap

lemma initParListFull_len (cap n : ℕ) : (initParListFull cap n).length = cap := by
  simp [initParListFull]

lemma initParList_set_tail_eq (cap n : ℕ) (hm : max n 1 ≤ cap) :
    (initParList cap n).take (max n 1) ++ List.replicate (cap - max n 1) cap =
      initParListFull cap n := by
  apply List.ext_getElem
  · simp [initParList, initParListFull]; wr_omega
  · intro i h1 h2
    have hi : i < cap := by simpa [initParListFull] using h2
    simp only [initParListFull, List.getElem_map, List.getElem_range]
    by_cases him : i < max n 1
    · rw [List.getElem_append_left (by simp [initParList]; wr_omega), List.getElem_take]
      simp only [initParList, List.getElem_map, List.getElem_range, him, ↓reduceIte]
    · rw [List.getElem_append_right (by simp [initParList]; wr_omega), List.getElem_replicate]
      simp only [him, ↓reduceIte]

/-- Initial free-ID stack `freeStack[i] = m0 + i` for `i < cap - m0`, `0` otherwise. -/
def initFreeList (cap n : ℕ) : List ℕ :=
  let m := max n 1
  (List.range cap).map fun i => if i < cap - m then m + i else 0

lemma initFreeList_len (cap n : ℕ) : (initFreeList cap n).length = cap := by
  simp [initFreeList]

lemma initFreeList_take (cap n : ℕ) (_hm : max n 1 ≤ cap) :
    (initFreeList cap n).take (cap - max n 1) =
      (List.range (cap - max n 1)).map (fun i => max n 1 + i) := by
  apply List.ext_getElem
  · simp [initFreeList]
  · intro i h1 h2
    have hi : i < cap - max n 1 := by simpa using h2
    simp only [initFreeList, List.getElem_take, List.getElem_map, List.getElem_range, hi, ↓reduceIte]

/-- Reverse order `[m - 1, m - 2, ..., 0]` used for bottom-up rebuild of `emptyHeapAT n`. -/
def initRevOrder (m : ℕ) : List ℕ :=
  (List.range m).map fun i => m - 1 - i

lemma initRevOrder_len (m : ℕ) : (initRevOrder m).length = m := by simp [initRevOrder]

lemma initRevOrder_nodup (m : ℕ) : (initRevOrder m).Nodup := by
  unfold initRevOrder
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  simp only [List.mem_range] at ha hb
  wr_omega

/-- Generic `TdRebuildPre` for `emptyHeapAT n` along `initRevOrder (max n 1)` for ANY symmetric
automaton `A` whose `ExtraPre` holds at every node. -/
theorem emptyHeapAT_rebuildPre {Q : Type*} {ws n cap ell S scrWords : ℕ}
    {A : ∀ ell' : ℕ, DetTDAutomaton ell' Q}
    (hsym : (A ell).IsSymmetric)
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {ctx : List ℕ} {dyn0 : TdDynArrays}
    (hm_cap : max n 1 ≤ cap) (hell : 1 ≤ ell + 1)
    (hctx : CtxOk ell ctx) (hscr : 1 ≤ scrWords)
    (hd0_h : dyn0.hList.length = cap) (hd0_s : dyn0.sList.length = cap)
    (hd0_c : dyn0.cList.length = cap) (hd0_st : dyn0.stateFlat.length = cap * S)
    (hws : cap + cap * ((ell + 1) * (ell + 1)) + cap * S + 3 * (ell + 1) + scrWords + max n 1 + 64 < 2 ^ ws)
    (hExtra : ∀ (i : Fin (max n 1)) (dyn : TdDynArrays),
      let m := max n 1
      let d : TdRebuildIn Q := {
        cap := cap, ell := ell, S := S, scrWords := scrWords,
        order := initRevOrder m,
        parList := initParListFull cap n,
        leftList := initLeftList cap n,
        rightList := initRightList cap n,
        blList := initBLList cap n,
        bagFlat := initBagFlat cap (ell + 1) n,
        edgesFlat := List.replicate (cap * ((ell + 1) * (ell + 1))) 0,
        dyn0 := dyn0,
        hbOf := fun x => if hx : x < m then bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅ else ⟨∅, ∅⟩,
        qOf := fun x => if hx : x < m then
          (A ell).run hsym (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
            (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
            ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) ⟨x, hx⟩
          else (A ell).init ⟨⊥, ∅, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩,
        ctx := ctx }
      ExtraPre (d.nodeAt dyn i.1).toEvalIn) :
    let m := max n 1
    let d : TdRebuildIn Q := {
      cap := cap, ell := ell, S := S, scrWords := scrWords,
      order := initRevOrder m,
      parList := initParListFull cap n,
      leftList := initLeftList cap n,
      rightList := initRightList cap n,
      blList := initBLList cap n,
      bagFlat := initBagFlat cap (ell + 1) n,
      edgesFlat := List.replicate (cap * ((ell + 1) * (ell + 1))) 0,
      dyn0 := dyn0,
      hbOf := fun x => if hx : x < m then bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅ else ⟨∅, ∅⟩,
      qOf := fun x => if hx : x < m then
        (A ell).run hsym (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
          (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) ⟨x, hx⟩
        else (A ell).init ⟨⊥, ∅, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩,
      ctx := ctx }
    TdRebuildPre ws A StateRep CtxOk ExtraPre d := by
  intro m d
  wr_set B := ell + 1
  have hord_len : d.order.length = m := initRevOrder_len m
  have hord_get : ∀ i (hi : i < m), d.order[i]'(by wr_omega) = m - 1 - i := fun i hi => by
    simp [d, initRevOrder]
  have hord_getD : ∀ i < m, d.order.getD i 0 = m - 1 - i := fun i hi => by
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact hord_get i hi
  have hpar_get : ∀ x < m, d.parList.getD x cap = if x = 0 then cap else (x - 1) / 2 := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [show d.parList = initParListFull cap n from rfl, initParListFull_len]; wr_omega)]
    change (initParListFull cap n)[x]'_ = _
    simp only [initParListFull, List.getElem_map, List.getElem_range]
    exact ite_eq_left_iff.mpr (fun hn => absurd (show x < max n 1 from hx) hn)
  have hleft_get : ∀ x < m, d.leftList.getD x cap = if 2 * x + 1 < m then 2 * x + 1 else cap := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [show d.leftList = initLeftList cap n from rfl, initLeftList_len]; wr_omega)]
    change (initLeftList cap n)[x]'_ = _
    simp only [initLeftList, List.getElem_map, List.getElem_range]
    exact ite_eq_left_iff.mpr (fun hn => absurd (show x < max n 1 from hx) hn)
  have hright_get : ∀ x < m, d.rightList.getD x cap = if 2 * x + 2 < m then 2 * x + 2 else cap := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [show d.rightList = initRightList cap n from rfl, initRightList_len]; wr_omega)]
    change (initRightList cap n)[x]'_ = _
    simp only [initRightList, List.getElem_map, List.getElem_range]
    exact ite_eq_left_iff.mpr (fun hn => absurd (show x < max n 1 from hx) hn)
  have hbl_get : ∀ x (hx : x < m), d.blList.getD x 0 = ((emptyHeapAT n).bag ⟨x, hx⟩).card := fun x hx => by
    unfold d; dsimp only [initBLList, emptyHeapAT]
    by_cases hn : n = 0
    · simp [hn, show x < cap by wr_omega]
    · simp only [hn, ↓reduceIte]
      rw [List.getD_eq_getElem _ 0 (by simp; wr_omega)]
      simp [show x < n by wr_omega]
  have hbag_row : ∀ x (hx : x < m), flatRow d.bagFlat B x = encodeBagRow B ((emptyHeapAT n).bag ⟨x, hx⟩) := by
    intro x hx
    have hx_cap : x < cap := by wr_omega
    apply List.ext_getElem
    · rw [flatRow_length (initBagFlat_len cap B n) hx_cap, encodeBagRow_length]
      dsimp only [emptyHeapAT]; split_ifs <;> simp
      wr_omega
    · intro j hj1 hj2
      have hjB : j < B := by rw [flatRow_length (initBagFlat_len cap B n) hx_cap] at hj1; exact hj1
      have hidx : x * B + j < cap * B := by
        have : (x + 1) * B ≤ cap * B := Nat.mul_le_mul_right B hx_cap
        have : x * B + B = (x + 1) * B := by ring
        wr_omega
      simp only [flatRow, List.getElem_take, List.getElem_drop]
      dsimp only [d, initBagFlat, emptyHeapAT]
      by_cases hn : n = 0
      · simp [hn, encodeBagRow]
      · simp only [hn, ↓reduceIte, List.getElem_map, List.getElem_range]
        have hdiv : (x * B + j) / B = x := by
          rw [Nat.mul_comm x B, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hjB, Nat.add_zero]
        have hmod : (x * B + j) % B = j := by
          rw [Nat.mul_comm x B, Nat.mul_add_mod, Nat.mod_eq_of_lt hjB]
        rw [hdiv, hmod]
        have hxn : x < n := by wr_omega
        simp only [hxn, true_and, encodeBagRow, Finset.sort_singleton]
        cases j with
        | zero => simp
        | succ j' => simp
  have hedge_row : ∀ x (hx : x < m),
      flatRow d.edgesFlat (B * B) x = encodeClAdj B (bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅) := by
    intro x hx
    have hx_cap : x < cap := by wr_omega
    apply List.ext_getElem
    · rw [flatRow_length (by simp [d, B]) hx_cap, encodeClAdj_length]
    · intro j hj1 hj2
      have hjBB : j < B * B := by rwa [encodeClAdj_length] at hj2
      simp only [d, flatRow, List.getElem_take, List.getElem_drop, List.getElem_replicate]
      rw [← List.getD_eq_getElem _ 0 hj2]
      have hBpos : 0 < B := by wr_omega
      have hr : j / B < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hjBB)
      have hc : j % B < B := Nat.mod_lt j hBpos
      have hjeq : (j / B) * B + j % B = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j B
      rw [← hjeq, encodeClAdj_getD hr hc]
      cases ((bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅).verts.sort (· ≤ ·))[j / B]? <;>
        cases ((bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅).verts.sort (· ≤ ·))[j % B]? <;>
        simp [bagFinGraph, FinGraph.toSimpleGraph]
  have hhb_card : ∀ x (hx : x < m), (d.hbOf x).verts.card ≤ B := fun x hx => by
    simp only [d, hx, ↓reduceDIte, bagFinGraph, emptyHeapAT]; split_ifs <;> simp
    wr_omega
  refine ⟨initRevOrder_nodup m, initParListFull_len cap n, initLeftList_len cap n,
    initRightList_len cap n, initBLList_len cap n, initBagFlat_len cap B n,
    by simp [d], hd0_h, hd0_s, hd0_c, hd0_st, hctx, hscr, by rw [hord_len]; exact hws, ?_⟩
  intro i hi
  have him : i < m := by wr_omega
  wr_set x := d.order[i]'hi
  have hx_eq : x = m - 1 - i := hord_get i him
  have hxm : x < m := by wr_omega
  have hx_cap : x < cap := by wr_omega
  have hpx_eq : d.parList.getD x cap = if x = 0 then cap else (x - 1) / 2 := hpar_get x hxm
  have hlx_eq : d.leftList.getD x cap = if 2 * x + 1 < m then 2 * x + 1 else cap := hleft_get x hxm
  have hrx_eq : d.rightList.getD x cap = if 2 * x + 2 < m then 2 * x + 2 else cap := hright_get x hxm
  have hdcap : d.cap = cap := rfl
  refine ⟨hx_cap, by rw [hdcap, hpx_eq]; split_ifs <;> wr_omega,
    by simp only [d, hxm, ↓reduceDIte]; exact bagFinGraph_isCanonical _ _,
    hhb_card x hxm,
    by simp only [d, hxm, ↓reduceDIte, bagFinGraph]; exact hbl_get x hxm,
    by simp only [d, hxm, ↓reduceDIte, bagFinGraph]; exact hbag_row x hxm,
    by simp only [d, hxm, ↓reduceDIte]; exact hedge_row x hxm,
    ?_, ?_, ?_, ?_⟩
  · intro hp_lt
    simp only [hdcap] at hp_lt ⊢
    have hx0 : x ≠ 0 := by intro h0; rw [hpx_eq, ite_eq_left_iff.mpr (fun hn => absurd h0 hn)] at hp_lt; wr_omega
    have hpe : d.parList.getD x cap = (x - 1) / 2 := by rw [hpx_eq, ite_eq_right_iff.mpr (fun hp => absurd hp hx0)]
    have hpm : (x - 1) / 2 < m := by wr_omega
    rw [hpe]
    refine ⟨by wr_omega,
      by simp only [d, hpm, ↓reduceDIte, bagFinGraph]; exact hbl_get _ hpm,
      hhb_card _ hpm,
      by simp only [d, hpm, ↓reduceDIte, bagFinGraph]; exact hbag_row _ hpm⟩
  · intro hord1
    simp only [hdcap] at hord1 ⊢
    have h1m : 2 * x + 1 < m := by
      by_contra hnot
      have h2m : ¬ 2 * x + 2 < m := by wr_omega
      dsimp only [tdChildOrder] at hord1
      rw [hlx_eq, hrx_eq, ite_eq_right_iff.mpr (fun hp => absurd hp hnot),
        ite_eq_right_iff.mpr (fun hp => absurd hp h2m)] at hord1
      simp at hord1
    have hy_eq : (tdChildOrder cap (d.leftList.getD x cap) (d.rightList.getD x cap)).2.1 = 2 * x + 1 := by
      dsimp only [tdChildOrder]
      rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn)]
      simp only [show 2 * x + 1 < cap by wr_omega, ↓reduceIte]
      split_ifs <;> rfl
    rw [hy_eq]
    have hpy : d.parList.getD (2 * x + 1) cap = x := by
      rw [hpar_get (2 * x + 1) h1m, ite_eq_right_iff.mpr (fun hp => by wr_omega)]; wr_omega
    have hbefore : ∃ j < i, d.order.getD j 0 = 2 * x + 1 :=
      ⟨m - 1 - (2 * x + 1), by wr_omega, by rw [hord_getD _ (by wr_omega)]; wr_omega⟩
    refine ⟨by wr_omega, by wr_omega, hpy,
      by simp only [d, h1m, ↓reduceDIte, bagFinGraph]; exact hbl_get _ h1m,
      hhb_card _ h1m,
      by simp only [d, h1m, ↓reduceDIte, bagFinGraph]; exact hbag_row _ h1m,
      fun j hij hjl => by rw [hord_getD j (by wr_omega)]; wr_omega,
      fun hall => by obtain ⟨j, hj, hje⟩ := hbefore; exact absurd hje (hall j hj)⟩
  · intro hord2
    simp only [hdcap] at hord2 ⊢
    have h1m : 2 * x + 1 < m := by
      by_contra hnot; have h2m : ¬ 2 * x + 2 < m := by wr_omega
      dsimp only [tdChildOrder] at hord2
      rw [hlx_eq, hrx_eq, ite_eq_right_iff.mpr (fun hp => absurd hp hnot),
        ite_eq_right_iff.mpr (fun hp => absurd hp h2m)] at hord2
      simp at hord2
    have h2m : 2 * x + 2 < m := by
      by_contra hnot
      dsimp only [tdChildOrder] at hord2
      rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
        ite_eq_right_iff.mpr (fun hp => absurd hp hnot)] at hord2
      simp [show 2 * x + 1 < cap by wr_omega] at hord2
    have hy_eq : (tdChildOrder cap (d.leftList.getD x cap) (d.rightList.getD x cap)).2.1 = 2 * x + 1 := by
      dsimp only [tdChildOrder]
      rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
        ite_eq_left_iff.mpr (fun hn => absurd h2m hn)]
      simp [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega]
    have hz_eq : (tdChildOrder cap (d.leftList.getD x cap) (d.rightList.getD x cap)).2.2 = 2 * x + 2 := by
      dsimp only [tdChildOrder]
      rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
        ite_eq_left_iff.mpr (fun hn => absurd h2m hn)]
      simp [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega]
    rw [hy_eq, hz_eq]
    have hpz : d.parList.getD (2 * x + 2) cap = x := by
      rw [hpar_get (2 * x + 2) h2m, ite_eq_right_iff.mpr (fun hp => by wr_omega)]; wr_omega
    have hbefore : ∃ j < i, d.order.getD j 0 = 2 * x + 2 :=
      ⟨m - 1 - (2 * x + 2), by wr_omega, by rw [hord_getD _ (by wr_omega)]; wr_omega⟩
    refine ⟨by wr_omega, by wr_omega, by wr_omega, hpz,
      by simp only [d, h2m, ↓reduceDIte, bagFinGraph]; exact hbl_get _ h2m,
      hhb_card _ h2m,
      by simp only [d, h2m, ↓reduceDIte, bagFinGraph]; exact hbag_row _ h2m,
      fun j hij hjl => by rw [hord_getD j (by wr_omega)]; wr_omega,
      fun hall => by obtain ⟨j, hj, hje⟩ := hbefore; exact absurd hje (hall j hj)⟩
  · intro dyn hinv
    have hord_arity_eq : ∀ (a b : ℕ), (tdChildOrder cap a b).1 =
        if a < cap then (if b < cap then 2 else 1) else if b < cap then 1 else 0 := fun a b => by
      unfold tdChildOrder; split_ifs <;> rfl
    have heval : tdAutEvalResult A (d.nodeAt dyn x).toEvalIn = d.qOf x := by
      have hnd_HB : (d.nodeAt dyn x).toEvalIn.HB = bagFinGraph ((emptyHeapAT n).bag ⟨x, hxm⟩) ∅ := by
        simp [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, hxm]
      have hnd_X : (d.nodeAt dyn x).toEvalIn.X = (emptyHeapAT n).adhesion ⟨x, hxm⟩ := by
        change (if d.parList.getD x cap = cap then ∅
          else (d.hbOf x).verts ∩ (d.hbOf (d.parList.getD x cap)).verts) = (emptyHeapAT n).adhesion ⟨x, hxm⟩
        rw [hpx_eq, emptyHeapAT_adhesion]
        by_cases hx0 : x = 0
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hx0 hn)]; simp
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx0),
            ite_eq_right_iff.mpr (fun hp => by wr_omega)]
          simp only [d, hxm, show (x - 1) / 2 < m by wr_omega, ↓reduceDIte, bagFinGraph, emptyHeapAT]
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte]
            exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr (by wr_omega))
      have hch_x := emptyHeapTree_children n ⟨x, hxm⟩
      have hord_arity_le : (d.nodeAt dyn x).toEvalIn.arity ≤ 2 := by
        unfold TdRebuildIn.nodeAt TdRecomputeNodeIn.toEvalIn tdChildOrder
        dsimp only; split_ifs <;> wr_omega
      have hres := tdAutEvalResult_eq_run (emptyHeapAT_isAnnotatedTD (numColors := 0) n)
        (emptyHeapTree_isBinary n) A hsym ⟨x, hxm⟩ (d.nodeAt dyn x).toEvalIn rfl
        hnd_HB hnd_X
        (fun har0 => by
          have h1n : ¬ 2 * x + 1 < m := by
            intro h1
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn] at har0
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1 hn), hord_arity_eq] at har0
            simp only [show 2 * x + 1 < cap by wr_omega, ↓reduceIte] at har0
            split_ifs at har0
          have h2n : ¬ 2 * x + 2 < m := by wr_omega
          change (emptyHeapTree n).children ⟨x, hxm⟩ = ∅
          rw [hch_x]; simp only [show ¬ 2 * x + 1 < max n 1 from h1n, show ¬ 2 * x + 2 < max n 1 from h2n,
            ↓reduceDIte, Finset.union_empty])
        (fun har1 => by
          have h1m : 2 * x + 1 < m := by
            by_contra h1; have h2 : ¬ 2 * x + 2 < m := by wr_omega
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn] at har1
            rw [hlx_eq, hrx_eq, ite_eq_right_iff.mpr (fun hp => absurd hp h1),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2), hord_arity_eq] at har1
            simp at har1
          have h2n : ¬ 2 * x + 2 < m := by
            intro h2
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn] at har1
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2 hn), hord_arity_eq] at har1
            simp [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega] at har1
          refine ⟨⟨2 * x + 1, h1m⟩, ?_, ?_, ?_⟩
          · change (emptyHeapTree n).children ⟨x, hxm⟩ = {⟨2 * x + 1, h1m⟩}
            rw [hch_x]; simp only [show 2 * x + 1 < max n 1 from h1m, show ¬ 2 * x + 2 < max n 1 from h2n,
              ↓reduceDIte, Finset.union_empty]
          · rw [emptyHeapAT_adhesion]
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdChildOrder]
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2n)]
            simp only [show 2 * x + 1 < cap by wr_omega, lt_self_iff_false, ↓reduceIte,
              d, hxm, h1m, ↓reduceDIte, bagFinGraph, emptyHeapAT]
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte]
              exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr (by wr_omega))
          · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdChildOrder]
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2n)]
            simp only [show 2 * x + 1 < cap by wr_omega, lt_self_iff_false, ↓reduceIte, d, h1m, ↓reduceDIte])
        (fun har2 => by
          have h1m : 2 * x + 1 < m := by
            by_contra h1; have h2 : ¬ 2 * x + 2 < m := by wr_omega
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn] at har2
            rw [hlx_eq, hrx_eq, ite_eq_right_iff.mpr (fun hp => absurd hp h1),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2), hord_arity_eq] at har2
            simp at har2
          have h2m : 2 * x + 2 < m := by
            by_contra h2
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn] at har2
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2), hord_arity_eq] at har2
            simp [show 2 * x + 1 < cap by wr_omega] at har2
          refine ⟨⟨2 * x + 1, h1m⟩, ⟨2 * x + 2, h2m⟩, by simp [Fin.ext_iff], ?_, ?_, ?_, ?_, ?_⟩
          · change (emptyHeapTree n).children ⟨x, hxm⟩ = {⟨2 * x + 1, h1m⟩, ⟨2 * x + 2, h2m⟩}
            rw [hch_x]; simp only [show 2 * x + 1 < max n 1 from h1m, show 2 * x + 2 < max n 1 from h2m,
              ↓reduceDIte]; rfl
          · rw [emptyHeapAT_adhesion]
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdChildOrder]
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2m hn)]
            simp only [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega, ↓reduceIte,
              d, hxm, h1m, ↓reduceDIte, bagFinGraph, emptyHeapAT]
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte]
              exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr (by wr_omega))
          · rw [emptyHeapAT_adhesion]
            dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdChildOrder]
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2m hn)]
            simp only [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega, ↓reduceIte,
              d, hxm, h2m, ↓reduceDIte, bagFinGraph, emptyHeapAT]
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte]
              exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr (by wr_omega))
          · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdChildOrder]
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2m hn)]
            simp only [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega, ↓reduceIte, d, h1m, ↓reduceDIte]
          · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdChildOrder]
            rw [hlx_eq, hrx_eq, ite_eq_left_iff.mpr (fun hn => absurd h1m hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2m hn)]
            simp only [show 2 * x + 1 < cap by wr_omega, show 2 * x + 2 < cap by wr_omega, ↓reduceIte, d, h2m, ↓reduceDIte])
        hord_arity_le
      simpa [d, hxm] using hres
    -- By strong induction on `m - y`, every already-rebuilt node `y > x` has exact heap stats!
    have hstats_eq : ∀ (y : ℕ), y < m → x < y →
        dyn.hList.getD y 0 = heapHeight m y ∧
        dyn.sList.getD y 0 = heapSize m y ∧
        dyn.cList.getD y 0 = heapCmp n m y := by
      intro y hym hxy
      induction step : m - y using Nat.strongRecOn generalizing y with
      | ind step ih =>
        wr_set jy := m - 1 - y
        have hjy_lt : jy < i := by wr_omega
        have hstep_y := hinv.2.2.2.2.2.2 jy hjy_lt
        have hord_jy : d.order.getD jy 0 = y := by rw [hord_getD jy (by wr_omega)]; wr_omega
        dsimp only at hstep_y
        rw [hord_jy, hleft_get y hym, hright_get y hym] at hstep_y
        have hhl : (if (if 2 * y + 1 < m then 2 * y + 1 else cap) < cap then
            dyn.hList.getD (if 2 * y + 1 < m then 2 * y + 1 else cap) 0 else 0) =
            if 2 * y + 1 < m then heapHeight m (2 * y + 1) else 0 := by
          by_cases h1 : 2 * y + 1 < m
          · simp only [h1, ↓reduceIte, show 2 * y + 1 < cap by wr_omega]
            exact (ih (m - (2 * y + 1)) (by wr_omega) (2 * y + 1) h1 (by wr_omega) rfl).1
          · simp [h1]
        have hhr : (if (if 2 * y + 2 < m then 2 * y + 2 else cap) < cap then
            dyn.hList.getD (if 2 * y + 2 < m then 2 * y + 2 else cap) 0 else 0) =
            if 2 * y + 2 < m then heapHeight m (2 * y + 2) else 0 := by
          by_cases h2 : 2 * y + 2 < m
          · simp only [h2, ↓reduceIte, show 2 * y + 2 < cap by wr_omega]
            exact (ih (m - (2 * y + 2)) (by wr_omega) (2 * y + 2) h2 (by wr_omega) rfl).1
          · simp [h2]
        have hsl : (if (if 2 * y + 1 < m then 2 * y + 1 else cap) < cap then
            dyn.sList.getD (if 2 * y + 1 < m then 2 * y + 1 else cap) 0 else 0) =
            if 2 * y + 1 < m then heapSize m (2 * y + 1) else 0 := by
          by_cases h1 : 2 * y + 1 < m
          · simp only [h1, ↓reduceIte, show 2 * y + 1 < cap by wr_omega]
            exact (ih (m - (2 * y + 1)) (by wr_omega) (2 * y + 1) h1 (by wr_omega) rfl).2.1
          · simp [h1]
        have hsr : (if (if 2 * y + 2 < m then 2 * y + 2 else cap) < cap then
            dyn.sList.getD (if 2 * y + 2 < m then 2 * y + 2 else cap) 0 else 0) =
            if 2 * y + 2 < m then heapSize m (2 * y + 2) else 0 := by
          by_cases h2 : 2 * y + 2 < m
          · simp only [h2, ↓reduceIte, show 2 * y + 2 < cap by wr_omega]
            exact (ih (m - (2 * y + 2)) (by wr_omega) (2 * y + 2) h2 (by wr_omega) rfl).2.1
          · simp [h2]
        have hcl : (if (if 2 * y + 1 < m then 2 * y + 1 else cap) < cap then
            dyn.cList.getD (if 2 * y + 1 < m then 2 * y + 1 else cap) 0 else 0) =
            if 2 * y + 1 < m then heapCmp n m (2 * y + 1) else 0 := by
          by_cases h1 : 2 * y + 1 < m
          · simp only [h1, ↓reduceIte, show 2 * y + 1 < cap by wr_omega]
            exact (ih (m - (2 * y + 1)) (by wr_omega) (2 * y + 1) h1 (by wr_omega) rfl).2.2
          · simp [h1]
        have hcr : (if (if 2 * y + 2 < m then 2 * y + 2 else cap) < cap then
            dyn.cList.getD (if 2 * y + 2 < m then 2 * y + 2 else cap) 0 else 0) =
            if 2 * y + 2 < m then heapCmp n m (2 * y + 2) else 0 := by
          by_cases h2 : 2 * y + 2 < m
          · simp only [h2, ↓reduceIte, show 2 * y + 2 < cap by wr_omega]
            exact (ih (m - (2 * y + 2)) (by wr_omega) (2 * y + 2) h2 (by wr_omega) rfl).2.2
          · simp [h2]
        have hadh_y : (if d.parList.getD y cap = cap then ∅
            else (d.hbOf y).verts ∩ (d.hbOf (d.parList.getD y cap)).verts) = ∅ := by
          rw [hpar_get y hym]
          by_cases hy0 : y = 0
          · simp [hy0]
          · simp only [hy0, ↓reduceIte, show (y - 1) / 2 ≠ cap by wr_omega, d, hym,
              show (y - 1) / 2 < m by wr_omega, ↓reduceDIte, bagFinGraph, emptyHeapAT]
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte]
              exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr (by wr_omega))
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep_y.1, hhl, hhr]; conv_rhs => rw [heapHeight]; simp [hym]
        · rw [hstep_y.2.1, hsl, hsr]; conv_rhs => rw [heapSize]; simp [hym]
        · rw [hstep_y.2.2.1, hcl, hcr, hadh_y, Finset.card_empty, Nat.sub_zero]
          simp only [d, hym, ↓reduceDIte, bagFinGraph, emptyHeapAT, heapCmp]
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, Finset.card_singleton]
            conv_rhs => rw [heapSize]
            simp only [hym, ↓reduceDIte]; wr_omega
    have hhl_le : (if d.leftList.getD x cap < cap then dyn.hList.getD (d.leftList.getD x cap) 0 else 0) ≤ m := by
      rw [hlx_eq]
      by_cases h1 : 2 * x + 1 < m
      · simp only [h1, ↓reduceIte, show 2 * x + 1 < cap by wr_omega]
        rw [(hstats_eq (2 * x + 1) h1 (by wr_omega)).1]; exact heapHeight_le_m m _
      · simp [h1]
    have hhr_le : (if d.rightList.getD x cap < cap then dyn.hList.getD (d.rightList.getD x cap) 0 else 0) ≤ m := by
      rw [hrx_eq]
      by_cases h2 : 2 * x + 2 < m
      · simp only [h2, ↓reduceIte, show 2 * x + 2 < cap by wr_omega]
        rw [(hstats_eq (2 * x + 2) h2 (by wr_omega)).1]; exact heapHeight_le_m m _
      · simp [h2]
    have hsl_le : (if d.leftList.getD x cap < cap then dyn.sList.getD (d.leftList.getD x cap) 0 else 0) ≤ m := by
      rw [hlx_eq]
      by_cases h1 : 2 * x + 1 < m
      · simp only [h1, ↓reduceIte, show 2 * x + 1 < cap by wr_omega]
        rw [(hstats_eq (2 * x + 1) h1 (by wr_omega)).2.1]; exact heapSize_le_m m _
      · simp [h1]
    have hsr_le : (if d.rightList.getD x cap < cap then dyn.sList.getD (d.rightList.getD x cap) 0 else 0) ≤ m := by
      rw [hrx_eq]
      by_cases h2 : 2 * x + 2 < m
      · simp only [h2, ↓reduceIte, show 2 * x + 2 < cap by wr_omega]
        rw [(hstats_eq (2 * x + 2) h2 (by wr_omega)).2.1]; exact heapSize_le_m m _
      · simp [h2]
    have hcl_le : (if d.leftList.getD x cap < cap then dyn.cList.getD (d.leftList.getD x cap) 0 else 0) ≤ m := by
      rw [hlx_eq]
      by_cases h1 : 2 * x + 1 < m
      · simp only [h1, ↓reduceIte, show 2 * x + 1 < cap by wr_omega]
        rw [(hstats_eq (2 * x + 1) h1 (by wr_omega)).2.2]
        unfold heapCmp; split_ifs; wr_omega; exact heapSize_le_m m _
      · simp [h1]
    have hcr_le : (if d.rightList.getD x cap < cap then dyn.cList.getD (d.rightList.getD x cap) 0 else 0) ≤ m := by
      rw [hrx_eq]
      by_cases h2 : 2 * x + 2 < m
      · simp only [h2, ↓reduceIte, show 2 * x + 2 < cap by wr_omega]
        rw [(hstats_eq (2 * x + 2) h2 (by wr_omega)).2.2]
        unfold heapCmp; split_ifs; wr_omega; exact heapSize_le_m m _
      · simp [h2]
    refine ⟨heval, hExtra ⟨x, hxm⟩ dyn, ?_, ?_, ?_⟩
    · dsimp only [d] at *; wr_omega
    · dsimp only [d] at *; wr_omega
    · dsimp only [d] at *; wr_omega

/-- Postcondition upgrade for `tdRebuildBottomUp` on `emptyHeapAT n` along `initRevOrder (max n 1)`:
gives exact `height`, `size`, `cmpsize`, and `StateRep` at every node `v : Fin (max n 1)`. -/
lemma emptyHeapAT_rebuildInv_full {Q : Type*} {n cap ell S : ℕ}
    {A : ∀ ell' : ℕ, DetTDAutomaton ell' Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {qOf : ℕ → Q} {dyn0 dyn : TdDynArrays}
    (hm_cap : max n 1 ≤ cap)
    (hinv : TdRebuildInv A StateRep cap ell S
      (initParListFull cap n) (initLeftList cap n) (initRightList cap n)
      (fun x => if hx : x < max n 1 then bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅ else ⟨∅, ∅⟩)
      qOf dyn0 (initRevOrder (max n 1)) (max n 1) dyn) :
    dyn.hList.length = cap ∧ dyn.sList.length = cap ∧ dyn.cList.length = cap ∧
    dyn.stateFlat.length = cap * S ∧
    (∀ v : Fin (max n 1),
      dyn.hList.getD v.1 0 = (emptyHeapAT n).tree.height v ∧
      dyn.sList.getD v.1 0 = (emptyHeapAT n).tree.size v ∧
      dyn.cList.getD v.1 0 = ((emptyHeapAT n).component v).card ∧
      StateRep ell ((emptyHeapAT n).adhesion v) (qOf v.1) (flatRow dyn.stateFlat S v.1)) := by
  wr_set m := max n 1
  have hord_getD : ∀ j < m, (initRevOrder m).getD j 0 = m - 1 - j := fun j hj => by
    rw [List.getD_eq_getElem _ 0 (by rw [initRevOrder_len]; exact hj)]
    simp [initRevOrder]
  have hpar_get : ∀ x < m, (initParListFull cap n).getD x cap = if x = 0 then cap else (x - 1) / 2 := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [initParListFull_len]; wr_omega)]
    unfold initParListFull
    simp only [List.getElem_map, List.getElem_range]
    exact ite_eq_left_iff.mpr (fun hn => absurd hx hn)
  have hleft_get : ∀ x < m, (initLeftList cap n).getD x cap = if 2 * x + 1 < m then 2 * x + 1 else cap := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [initLeftList_len]; wr_omega)]
    unfold initLeftList
    simp only [List.getElem_map, List.getElem_range]
    exact ite_eq_left_iff.mpr (fun hn => absurd hx hn)
  have hright_get : ∀ x < m, (initRightList cap n).getD x cap = if 2 * x + 2 < m then 2 * x + 2 else cap := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by rw [initRightList_len]; wr_omega)]
    unfold initRightList
    simp only [List.getElem_map, List.getElem_range]
    exact ite_eq_left_iff.mpr (fun hn => absurd hx hn)
  refine ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, ?_⟩
  intro ⟨y, hym⟩
  rw [show (emptyHeapAT n).tree.height ⟨y, hym⟩ = heapHeight m y from emptyHeapTree_height n ⟨y, hym⟩,
    show (emptyHeapAT n).tree.size ⟨y, hym⟩ = heapSize m y from emptyHeapTree_size n ⟨y, hym⟩,
    emptyHeapAT_component_card n ⟨y, hym⟩]
  induction step : m - y using Nat.strongRecOn generalizing y with
  | ind step ih =>
    wr_set jy := m - 1 - y
    have hjy_lt : jy < m := by wr_omega
    have hstep_y := hinv.2.2.2.2.2.2 jy hjy_lt
    have hord_jy : (initRevOrder m).getD jy 0 = y := by rw [hord_getD jy hjy_lt]; wr_omega
    dsimp only at hstep_y
    change (let x := (initRevOrder m).getD jy 0; _) at hstep_y
    dsimp only at hstep_y
    rw [hord_jy, hleft_get y hym, hright_get y hym] at hstep_y
    have hym' : y < m := hym
    have hadh_y : (if (initParListFull cap n).getD y cap = cap then ∅
        else (if hx : y < m then bagFinGraph ((emptyHeapAT n).bag ⟨y, hx⟩) ∅ else ⟨∅, ∅⟩).verts ∩
          (if hx : (initParListFull cap n).getD y cap < m then
            bagFinGraph ((emptyHeapAT n).bag ⟨(initParListFull cap n).getD y cap, hx⟩) ∅ else ⟨∅, ∅⟩).verts) =
        (emptyHeapAT n).adhesion ⟨y, hym⟩ := by
      rw [emptyHeapAT_adhesion, hpar_get y hym]
      by_cases hy0 : y = 0
      · simp [hy0]
      · simp only [hy0, ↓reduceIte, show (y - 1) / 2 ≠ cap by wr_omega, hym',
          show (y - 1) / 2 < m by wr_omega, ↓reduceDIte, bagFinGraph, emptyHeapAT]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          ext a; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, h2⟩; wr_omega
    have hhl : (if (if 2 * y + 1 < m then 2 * y + 1 else cap) < cap then
        dyn.hList.getD (if 2 * y + 1 < m then 2 * y + 1 else cap) 0 else 0) =
        if 2 * y + 1 < m then heapHeight m (2 * y + 1) else 0 := by
      by_cases h1 : 2 * y + 1 < m
      · simp only [h1, ↓reduceIte, show 2 * y + 1 < cap by wr_omega]
        exact (ih (m - (2 * y + 1)) (by wr_omega) (2 * y + 1) h1 rfl).1
      · simp [h1]
    have hhr : (if (if 2 * y + 2 < m then 2 * y + 2 else cap) < cap then
        dyn.hList.getD (if 2 * y + 2 < m then 2 * y + 2 else cap) 0 else 0) =
        if 2 * y + 2 < m then heapHeight m (2 * y + 2) else 0 := by
      by_cases h2 : 2 * y + 2 < m
      · simp only [h2, ↓reduceIte, show 2 * y + 2 < cap by wr_omega]
        exact (ih (m - (2 * y + 2)) (by wr_omega) (2 * y + 2) h2 rfl).1
      · simp [h2]
    have hsl : (if (if 2 * y + 1 < m then 2 * y + 1 else cap) < cap then
        dyn.sList.getD (if 2 * y + 1 < m then 2 * y + 1 else cap) 0 else 0) =
        if 2 * y + 1 < m then heapSize m (2 * y + 1) else 0 := by
      by_cases h1 : 2 * y + 1 < m
      · simp only [h1, ↓reduceIte, show 2 * y + 1 < cap by wr_omega]
        exact (ih (m - (2 * y + 1)) (by wr_omega) (2 * y + 1) h1 rfl).2.1
      · simp [h1]
    have hsr : (if (if 2 * y + 2 < m then 2 * y + 2 else cap) < cap then
        dyn.sList.getD (if 2 * y + 2 < m then 2 * y + 2 else cap) 0 else 0) =
        if 2 * y + 2 < m then heapSize m (2 * y + 2) else 0 := by
      by_cases h2 : 2 * y + 2 < m
      · simp only [h2, ↓reduceIte, show 2 * y + 2 < cap by wr_omega]
        exact (ih (m - (2 * y + 2)) (by wr_omega) (2 * y + 2) h2 rfl).2.1
      · simp [h2]
    have hcl : (if (if 2 * y + 1 < m then 2 * y + 1 else cap) < cap then
        dyn.cList.getD (if 2 * y + 1 < m then 2 * y + 1 else cap) 0 else 0) =
        if 2 * y + 1 < m then heapCmp n m (2 * y + 1) else 0 := by
      by_cases h1 : 2 * y + 1 < m
      · simp only [h1, ↓reduceIte, show 2 * y + 1 < cap by wr_omega]
        exact (ih (m - (2 * y + 1)) (by wr_omega) (2 * y + 1) h1 rfl).2.2.1
      · simp [h1]
    have hcr : (if (if 2 * y + 2 < m then 2 * y + 2 else cap) < cap then
        dyn.cList.getD (if 2 * y + 2 < m then 2 * y + 2 else cap) 0 else 0) =
        if 2 * y + 2 < m then heapCmp n m (2 * y + 2) else 0 := by
      by_cases h2 : 2 * y + 2 < m
      · simp only [h2, ↓reduceIte, show 2 * y + 2 < cap by wr_omega]
        exact (ih (m - (2 * y + 2)) (by wr_omega) (2 * y + 2) h2 rfl).2.2.1
      · simp [h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep_y.1, hhl, hhr]; conv_rhs => rw [heapHeight]; simp only [hym', ↓reduceDIte]
    · rw [hstep_y.2.1, hsl, hsr]; conv_rhs => rw [heapSize]; simp only [hym', ↓reduceDIte]
    · rw [hstep_y.2.2.1, hcl, hcr, hadh_y, emptyHeapAT_adhesion, Finset.card_empty, Nat.sub_zero]
      simp only [show y < max n 1 from hym, ↓reduceDIte, bagFinGraph, emptyHeapAT, heapCmp]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, Finset.card_singleton]
        conv_rhs => rw [heapSize]
        simp only [show y < max n 1 from hym, ↓reduceDIte]
        change (if 2 * y + 1 < max n 1 then heapSize (max n 1) (2 * y + 1) else 0) +
          (if 2 * y + 2 < max n 1 then heapSize (max n 1) (2 * y + 2) else 0) + 1 = _
        wr_omega
    · rw [← hadh_y]; exact hstep_y.2.2.2

/-- Assembles `DynTDCoreValid M k φ h a (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val`
from the initialized arrays after `tdInitEmptyTree`, retired-`par` fill, `clTdRebuildBottomUp`,
`witTdRebuildBottomUp`, and free-stack fill. -/
theorem emptyHeapAT_coreValid_of_rebuilds {numColors M k n : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays}
    (hM : 1 ≤ M)
    (hpar_m : h.ParamsMatch M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n)
    (hmLive : h.mLive = max n 1)
    (hroot : h.root = 0)
    (hnFree : h.nFree = h.cap - max n 1)
    (ha_par : a.par = initParListFull h.cap n)
    (ha_left : a.left = initLeftList h.cap n)
    (ha_right : a.right = initRightList h.cap n)
    (ha_bl : a.bagLen = initBLList h.cap n)
    (ha_bag : a.bag = initBagFlat h.cap (dynBagCap k) n)
    (ha_edges : a.edges = List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0)
    (ha_dep : a.dep = initDepList h.cap n)
    (ha_top : a.top = List.range n)
    (ha_free : a.freeStack = initFreeList h.cap n)
    (ha_h_len : a.height.length = h.cap) (ha_s_len : a.size.length = h.cap)
    (ha_c_len : a.cmp.length = h.cap)
    (ha_cl_len : a.clState.length = h.cap * dynScl k)
    (ha_wit_len : a.witState.length = h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (ha_stats : ∀ v : Fin (max n 1),
      a.height.getD v.1 0 = (emptyHeapAT n).tree.height v ∧
      a.size.getD v.1 0 = (emptyHeapAT n).tree.size v ∧
      a.cmp.getD v.1 0 = ((emptyHeapAT n).component v).card)
    (ha_cl : ∀ v : Fin (max n 1),
      clStateRowRep (leanSmallClosureC k) (dynEllAut k) ((emptyHeapAT n).adhesion v)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run (closureAutomaton_isSymmetric _ _)
          (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
          (BG := ⟨(ColoredGraph.empty numColors n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) v)
        (flatRow a.clState (dynScl k) v.1))
    (ha_wit : ∀ v : Fin (max n 1),
      witStateRep (dynEllAut k) n (witnessDTA (dynEllAut k) numColors φ).numStates
        ((emptyHeapAT n).adhesion v)
        ((hornerWitnessAutomaton (dynEllAut k) numColors (ColoredGraph.empty numColors n).colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _)
          (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
          (BG := ⟨(ColoredGraph.empty numColors n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) v)
        (flatRow a.witState (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) v.1)) :
    DynTDCoreValid M k φ h a (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val := by
  wr_set m := max n 1
  wr_set B := dynBagCap k
  have hcap_eq : h.cap = dynCap M k n := hpar_m.2.2.2.2.2.2.1
  have hm_lt_cap : m < h.cap := by
    rw [hcap_eq]
    exact lt_of_lt_of_le (emptyHeapAT_m_lt_shrinkT hM k n) (dynShrinkThreshLin_le_dynCap M k n)
  have hB_pos : 1 ≤ B := by have := dynBagCap_ge_19 k; wr_omega
  have hpar_get : ∀ x < h.cap, a.par.getD x h.cap =
      if x < m then (if x = 0 then h.cap else (x - 1) / 2) else h.cap := fun x hx => by
    rw [ha_par, List.getD_eq_getElem _ _ (by rw [initParListFull_len]; exact hx)]
    unfold initParListFull; simp only [List.getElem_map, List.getElem_range]; rfl
  have hleft_get : ∀ x < m, a.left.getD x h.cap = if 2 * x + 1 < m then 2 * x + 1 else h.cap := fun x hx => by
    rw [ha_left, List.getD_eq_getElem _ _ (by rw [initLeftList_len]; wr_omega)]
    unfold initLeftList; simp only [List.getElem_map, List.getElem_range]; rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
  have hright_get : ∀ x < m, a.right.getD x h.cap = if 2 * x + 2 < m then 2 * x + 2 else h.cap := fun x hx => by
    rw [ha_right, List.getD_eq_getElem _ _ (by rw [initRightList_len]; wr_omega)]
    unfold initRightList; simp only [List.getElem_map, List.getElem_range]; rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
  have hbl_get : ∀ x < h.cap, a.bagLen.getD x 0 = if n = 0 then 0 else if x < n then 1 else 0 := fun x hx => by
    rw [ha_bl]; unfold initBLList
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      rw [List.getD_eq_getElem _ 0 (by simp; exact hx)]; simp
    · simp only [hn, ↓reduceIte]
      rw [List.getD_eq_getElem _ 0 (by simp; exact hx)]; simp
  have hbag_row : ∀ v : Fin m, flatRow a.bag B v.1 = encodeBagRow B ((emptyHeapAT n).bag v) := fun ⟨x, hx⟩ => by
    have hx_cap : x < h.cap := by wr_omega
    rw [ha_bag]
    apply List.ext_getElem
    · rw [flatRow_length (initBagFlat_len h.cap B n) hx_cap, encodeBagRow_length]
      dsimp only [emptyHeapAT]; split_ifs <;> simp
      wr_omega
    · intro j hj1 hj2
      have hjB : j < B := by rw [flatRow_length (initBagFlat_len h.cap B n) hx_cap] at hj1; exact hj1
      have hidx : x * B + j < h.cap * B := by
        have : (x + 1) * B ≤ h.cap * B := Nat.mul_le_mul_right B hx_cap
        have : x * B + B = (x + 1) * B := by ring
        wr_omega
      simp only [flatRow, List.getElem_take, List.getElem_drop, initBagFlat, emptyHeapAT]
      by_cases hn : n = 0
      · simp [hn, encodeBagRow]
      · simp only [hn, ↓reduceIte, List.getElem_map, List.getElem_range]
        have hdiv : (x * B + j) / B = x := by
          rw [Nat.mul_comm x B, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hjB, Nat.add_zero]
        have hmod : (x * B + j) % B = j := by
          rw [Nat.mul_comm x B, Nat.mul_add_mod, Nat.mod_eq_of_lt hjB]
        rw [hdiv, hmod]
        have hxn : x < n := by wr_omega
        simp only [hxn, true_and, encodeBagRow, Finset.sort_singleton]
        cases j <;> simp
  have hedge_row : ∀ v : Fin m, flatRow a.edges (B * B) v.1 =
      encodeClAdj B (bagFinGraph ((emptyHeapAT n).bag v) ((emptyHeapAT n).edges v)) := fun ⟨x, hx⟩ => by
    have hx_cap : x < h.cap := by wr_omega
    rw [ha_edges]
    apply List.ext_getElem
    · rw [flatRow_length (by simp) hx_cap, encodeClAdj_length]
    · intro j hj1 hj2
      have hjBB : j < B * B := by rwa [encodeClAdj_length] at hj2
      simp only [flatRow, List.getElem_take, List.getElem_drop, List.getElem_replicate]
      rw [← List.getD_eq_getElem _ 0 hj2]
      have hr : j / B < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hjBB)
      have hc : j % B < B := Nat.mod_lt j (by wr_omega)
      have hjeq : (j / B) * B + j % B = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j B
      rw [← hjeq, encodeClAdj_getD hr hc]
      cases ((bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ((emptyHeapAT n).edges ⟨x, hx⟩)).verts.sort (· ≤ ·))[j / B]? <;>
        cases ((bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ((emptyHeapAT n).edges ⟨x, hx⟩)).verts.sort (· ≤ ·))[j % B]? <;>
        simp [bagFinGraph, emptyHeapAT, FinGraph.toSimpleGraph]
  have hchildren : ∀ v : Fin m,
      let l := a.left.getD v.1 h.cap
      let r := a.right.getD v.1 h.cap
      (l = h.cap → r = h.cap → (emptyHeapAT n).tree.children v = ∅) ∧
      (l < h.cap → r = h.cap → ∃ y : Fin m, y.1 = l ∧ (emptyHeapAT n).tree.children v = {y}) ∧
      (l = h.cap → r < h.cap → ∃ z : Fin m, z.1 = r ∧ (emptyHeapAT n).tree.children v = {z}) ∧
      (l < h.cap → r < h.cap → ∃ y z : Fin m, y ≠ z ∧ y.1 = l ∧ z.1 = r ∧
        (emptyHeapAT n).tree.children v = {y, z}) ∧
      l ≤ h.cap ∧ r ≤ h.cap := by
    intro ⟨x, hx⟩
    dsimp only
    rw [hleft_get x hx, hright_get x hx]
    have hch := emptyHeapTree_children n ⟨x, hx⟩
    refine ⟨?_, ?_, ?_, ?_, by split_ifs <;> wr_omega, by split_ifs <;> wr_omega⟩
    · intro hl hr
      have h1 : ¬ 2 * x + 1 < max n 1 := fun h => by rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hl; wr_omega
      have h2 : ¬ 2 * x + 2 < max n 1 := by wr_omega
      change (emptyHeapTree n).children ⟨x, hx⟩ = ∅
      rw [hch]; simp only [h1, h2, ↓reduceDIte, Finset.union_empty]
    · intro hl hr
      have h1 : 2 * x + 1 < max n 1 := by by_contra h; rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)] at hl; wr_omega
      have h2 : ¬ 2 * x + 2 < max n 1 := fun h => by rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hr; wr_omega
      refine ⟨⟨2 * x + 1, h1⟩, by rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)], ?_⟩
      change (emptyHeapTree n).children ⟨x, hx⟩ = {⟨2 * x + 1, h1⟩}
      rw [hch]; simp only [h1, h2, ↓reduceDIte, Finset.union_empty]
    · intro hl hr
      have h1 : ¬ 2 * x + 1 < max n 1 := fun h => by rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hl; wr_omega
      have h2 : ¬ 2 * x + 2 < max n 1 := by wr_omega
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)] at hr; wr_omega
    · intro hl hr
      have h1 : 2 * x + 1 < max n 1 := by by_contra h; rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)] at hl; wr_omega
      have h2 : 2 * x + 2 < max n 1 := by by_contra h; rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)] at hr; wr_omega
      refine ⟨⟨2 * x + 1, h1⟩, ⟨2 * x + 2, h2⟩, by simp [Fin.ext_iff],
        by rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)],
        by rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)], ?_⟩
      change (emptyHeapTree n).children ⟨x, hx⟩ = {⟨2 * x + 1, h1⟩, ⟨2 * x + 2, h2⟩}
      rw [hch]; simp only [h1, h2, ↓reduceDIte]; rfl
  have hwell_common : a.par.length = h.cap ∧ a.left.length = h.cap ∧ a.right.length = h.cap ∧
      a.bagLen.length = h.cap ∧ a.bag.length = h.cap * B ∧ a.edges.length = h.cap * (B * B) ∧
      a.height.length = h.cap ∧ a.size.length = h.cap ∧ a.cmp.length = h.cap ∧
      a.top.length = n := by
    refine ⟨ha_par ▸ initParListFull_len h.cap n, ha_left ▸ initLeftList_len h.cap n,
      ha_right ▸ initRightList_len h.cap n, ha_bl ▸ initBLList_len h.cap n,
      ha_bag ▸ initBagFlat_len h.cap B n, by rw [ha_edges]; simp,
      ha_h_len, ha_s_len, ha_c_len, by rw [ha_top]; simp⟩
  have hpar_eq : ∀ v : Fin (max n 1), a.par.getD v.1 h.cap =
      match (emptyHeapAT n).tree.parent v with | none => h.cap | some p => p.1 := fun ⟨x, hx⟩ => by
    rw [hpar_get x (by wr_omega), ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
    by_cases hx0 : x = 0 <;> simp [emptyHeapAT, emptyHeapTree, hx0]
  have hbl_eq : ∀ v : Fin m, a.bagLen.getD v.1 0 = ((emptyHeapAT n).bag v).card := fun ⟨x, hx⟩ => by
    rw [hbl_get x (by wr_omega)]
    dsimp only [emptyHeapAT]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, show x < n by wr_omega]
  have htop_eq : ∀ u (hu : u < n), a.top.getD u h.cap =
      ((emptyHeapAT n).toRootedTD.topNode (emptyHeapAT_isAnnotatedTD (numColors := numColors) n).1
        (Finset.mem_range.mpr hu)).1 := fun u hu => by
    rw [ha_top, List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_range]
    exact (congrArg Fin.val (emptyHeapAT_topNode (numColors := numColors) n hu)).symm
  refine ⟨hM, hpar_m, hmLive, by wr_omega, emptyHeapAT_isAnnotatedTD n, emptyHeapTree_isBinary n,
    emptyHeapAT_width k n, ?_, ?_,
    ha_dep ▸ initDepList_len h.cap n,
    ha_free ▸ initFreeList_len h.cap n, ?_, ?_, ?_, ?_⟩
  · -- `clRep`
    refine ⟨⟨by change h.root < h.cap; rw [hroot]; wr_omega, hwell_common.1, hwell_common.2.1, hwell_common.2.2.1,
        hwell_common.2.2.2.1, hwell_common.2.2.2.2.1, hwell_common.2.2.2.2.2.1,
        hwell_common.2.2.2.2.2.2.1, hwell_common.2.2.2.2.2.2.2.1, hwell_common.2.2.2.2.2.2.2.2.1,
        hwell_common.2.2.2.2.2.2.2.2.2, ha_cl_len⟩,
      fun v => lt_trans v.2 hm_lt_cap, Fin.val_injective, hroot,
      fun v => by
        have hp := hpar_eq v; dsimp only [DynTDArrays.toClFlatTD] at *
        cases hpx : (emptyHeapAT n).tree.parent v <;> (rw [hpx] at hp; exact hp),
      fun v => by dsimp only [DynTDArrays.toClFlatTD]; exact hchildren v,
      fun v => hbl_eq v, fun v => hbag_row v, fun v => hedge_row v,
      fun v => (ha_stats v).1, fun v => (ha_stats v).2.1, fun v => (ha_stats v).2.2,
      htop_eq, ha_cl⟩
  · -- `witRep`
    refine ⟨⟨by change h.root < h.cap; rw [hroot]; wr_omega, hwell_common.1, hwell_common.2.1, hwell_common.2.2.1,
        hwell_common.2.2.2.1, hwell_common.2.2.2.2.1, hwell_common.2.2.2.2.2.1,
        hwell_common.2.2.2.2.2.2.1, hwell_common.2.2.2.2.2.2.2.1, hwell_common.2.2.2.2.2.2.2.2.1,
        hwell_common.2.2.2.2.2.2.2.2.2, ha_wit_len⟩,
      fun v => lt_trans v.2 hm_lt_cap, Fin.val_injective, hroot,
      fun v => by
        have hp := hpar_eq v; dsimp only [DynTDArrays.toWitFlatTD] at *
        cases hpx : (emptyHeapAT n).tree.parent v <;> (rw [hpx] at hp; exact hp),
      fun v => by dsimp only [DynTDArrays.toWitFlatTD]; exact hchildren v,
      fun v => hbl_eq v, fun v => hbag_row v, fun v => hedge_row v,
      fun v => (ha_stats v).1, fun v => (ha_stats v).2.1, fun v => (ha_stats v).2.2,
      htop_eq, ha_wit⟩
  · -- `free_nodup`
    rw [ha_free, hnFree, initFreeList_take h.cap n (le_of_lt hm_lt_cap)]
    exact List.Nodup.map (fun _ _ h => by wr_omega) List.nodup_range
  · -- `free_lt`
    intro x hx
    rw [ha_free, hnFree, initFreeList_take h.cap n (le_of_lt hm_lt_cap), List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; wr_omega
  · -- `free_partition`
    intro x hx
    rw [ha_free, hnFree, initFreeList_take h.cap n (le_of_lt hm_lt_cap), List.mem_map]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩ ⟨i, hi, heq⟩; wr_omega
    · intro hnot
      have hxm : x < m := by
        by_contra hge
        exact hnot ⟨x - m, List.mem_range.mpr (by wr_omega), by wr_omega⟩
      exact ⟨⟨x, hxm⟩, rfl⟩
  · -- `retired_zero`
    intro x hx hnot
    have hxm : ¬ x < m := fun h => hnot ⟨x, h⟩ rfl
    refine ⟨?_, ?_⟩
    · rw [hbl_get x hx]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, show ¬ x < n by wr_omega]
    · rw [hpar_get x hx, ite_eq_right_iff.mpr (fun hp => absurd hp hxm)]

end EmptyInitBridge

end MinorDecomp.Dyn
