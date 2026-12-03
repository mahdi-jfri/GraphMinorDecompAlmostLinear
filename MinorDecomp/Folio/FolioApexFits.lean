/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexComputable
public import MinorDecomp.Folio.FolioApexSweepAlgo
public import MinorDecomp.Folio.FolioApexExitAlgo
public import MinorDecomp.Folio.FolioApexGlueAlgo
public import MinorDecomp.Folio.FolioApexOrderAlgo
public import MinorDecomp.Folio.FolioApexExpandAlgo
public import MinorDecomp.Dyn.Contract
public import MinorDecomp.Mso.Contract
public import MinorDecomp.Drivers.Contracts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Almost-Linear Budget, Width Bound Evaluator, and Threshold Tester for the apex-or-folio step of
Lemma 14.1

This file builds the parameter-accounting and capped-evaluation layer of `FolioApexContract`
(`MinorDecomp/Folio/ApexGridDefs.lean`) for **the apex-or-folio step of Lemma 14.1**:

1. **Width bound and global almost-linear budget (`folioApexWidthBound`, `folioApexBoundTime`,
   `folioApexBudget`):**
   * `folioApexWidthBound (p, a, d) := 3 * folioApexWidth p a d + a + 2` upper-bounds the glued tree
     decomposition width (`3 * kDyn + 2` per component plus `|X| = a` from gluing along `X`).
   * `folioApexBoundTime (p, a, d)` bounds both workspace and time of the runtime width-bound
     evaluator `folioApexBoundEntry`, proved `Computable`.
   * `folioApexBudget c_dyn C_wt C_bq (p, a, d) N` upper-bounds both total workspace and total time
     of the full apex-or-folio Word-RAM driver on any valid graph `G` with `G.size = N` and
     `|X| = a` (summed across all `r ≤ N` components of `G - X`, plus parameter/formula emission,
     one optional marker exit, and completion gluing), proved `AlmostLinear` in
     `folioApexBudget_almostLinear`.
2. **Computable threshold and polynomial domination (`folioApexThreshold`,
   `folioApexBudget_le_pow`):**
   * `folioApexThreshold θ_dyn θ_wt θ_bq (p, a, d)` is proved `Computable` and guarantees
     `folioApexBudget ≤ (N + 2) ^ dSpace`, `folioApexWidthBound ≤ (N + 2) ^ dSpace`, and
     `folioApexBoundTime ≤ (N + 2) ^ dSpace` for the fixed exponent
     `dSpace = 2 * e_dyn + e_wt + e_bq + 25` whenever `folioApexThreshold ≤ N`.
3. **Verified parameter-free Word-RAM procedures (`folioApexBoundEntry`, `folioApexFitsEntry`,
   `folioApexFitsMod`):**
   * `folioApexBoundEntry` meets `folioApexBoundSpec w folioApexWidthBound folioApexBoundTime`.
   * `folioApexFitsEntry` tests `folioApexThreshold θ_dyn θ_wt θ_bq (p, a, d) ≤ N` exactly via
     capped bytecode evaluation (`folioApexParamEmitMod`) and the three sub-testers (`dynFits`,
     `wtFits`, `bqFits`), meeting
     `thresholdFitsSpec3 w (folioApexThreshold ...) (folioApexFitsDegree ...) (folioApexFitsCost ...)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Dyn MinorDecomp.Mso
open MinorDecomp.FolioApexMso MinorDecomp.FolioApexCodeEval MinorDecomp.FolioApexComputable
open MinorDecomp.FolioApexSweep MinorDecomp.FolioApexExit MinorDecomp.FolioApexGlue

@[expose] public section

namespace FolioApexFits

/-! ## Section 1: Concrete base constant, width bound, budget, and threshold -/

/-- Maximum value stored in a list (or `0` for `[]`). -/
def listMax (xs : List ℕ) : ℕ :=
  xs.foldr max 0

lemma mem_le_listMax {xs : List ℕ} {v : ℕ} (hv : v ∈ xs) : v ≤ listMax xs := by
  induction xs with
  | nil => simp at hv
  | cons a tl ih =>
    simp only [List.mem_cons] at hv
    simp only [listMax, List.foldr_cons]
    rcases hv with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Concrete constant dominating all five compiled bytecode arrays (both lengths and word values)
as well as all small fixed word-size constants. Independent of `(p, a, d, N)`. -/
noncomputable def folioApexMinBase : ℕ :=
  let c1 := codeArr folioApexWidthCode
  let c2 := codeArr folioApexDynLenCode
  let c3 := codeArr folioApexDynWordCode
  let c4 := codeArr folioApexBagLenCode
  let c5 := codeArr folioApexBagWordCode
  max 2000
    (max (c1.length + c2.length + c3.length + c4.length + c5.length + 10)
      (max (listMax c1) (max (listMax c2) (max (listMax c3) (max (listMax c4) (listMax c5))))))

private lemma folioApexMinBase_bounds :
    2000 ≤ folioApexMinBase ∧
    (codeArr folioApexWidthCode).length + (codeArr folioApexDynLenCode).length + (codeArr folioApexDynWordCode).length +
      (codeArr folioApexBagLenCode).length + (codeArr folioApexBagWordCode).length + 10 ≤ folioApexMinBase ∧
    (∀ v ∈ codeArr folioApexWidthCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexDynLenCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexDynWordCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexBagLenCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexBagWordCode, v ≤ folioApexMinBase) := by
  unfold folioApexMinBase
  refine ⟨le_max_left _ _,
    le_trans (le_max_left _ _) (le_max_right _ _),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))⟩

/-- Glued treewidth bound returned by the apex-or-folio step of Lemma 14.1: each component
decomposition has width at most `3 * folioApexWidth p a d + 2`, and adding `X` (`|X| = a`) to every
bag adds `a`. -/
def folioApexWidthBound (q : ℕ × ℕ × ℕ) : ℕ :=
  3 * folioApexWidth q.1 q.2.1 q.2.2 + q.2.1 + 2

/-- `BagQuery` treewidth bound `3 * (kDyn + 1)` used on the stopped suffix quotient. -/
def folioApexKBq (q : ℕ × ℕ × ℕ) : ℕ :=
  widthTestBound (folioApexWidth q.1 q.2.1 q.2.2)

/-- Exact time and workspace budget of `folioApexBoundEntry` at `(p, a, d)`. -/
noncomputable def folioApexBoundTime (q : ℕ × ℕ × ℕ) : ℕ :=
  let p := q.1
  let a := q.2.1
  let d := q.2.2
  let mW := folioApexWidthMinCap p a d
  let cW := (codeArr folioApexWidthCode).length
  folioApexMinBase + p + a + d + encodeTriple p a d +
    evalCodeDoublingSpace mW + evalCodeDoublingCost mW + 10 * cW + 500

/-- Parameter-dependent emission overhead (independent of `N`) of `folioApexMainEntry`:
loading all five bytecode arrays and evaluating `kDyn`, `(folioApexFormula p a d).encode`,
and `(apexGridBagFormula p).encode` via doubling-cap evaluation. -/
noncomputable def folioApexParamOverhead (q : ℕ × ℕ × ℕ) : ℕ :=
  let p := q.1
  let a := q.2.1
  let d := q.2.2
  let pad := encodeTriple p a d
  let mW := folioApexWidthMinCap p a d
  let spD := emitCodeListDoublingSpace folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval pad
  let ctD := emitCodeListDoublingCost folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval pad
  let spB := emitCodeListDoublingSpace folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p
  let ctB := emitCodeListDoublingCost folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p
  let lD := (folioApexFormula p a d).encode.length
  let lB := (apexGridBagFormula p).encode.length
  20 * folioApexMinBase + p + a + d + pad + folioApexWidthBound q + folioApexKBq q +
    evalCodeDoublingSpace mW + evalCodeDoublingCost mW +
    lD + spD + ctD + lB + spB + ctB + 5000

/-- Global space and time budget `T (p, a, d) N` of `folioApexMainEntry` on a graph of size `N` with
`|X| = a`. Dominates both total bump-allocated heap space and total step count across:
* parameter/formula emission (`folioApexParamOverhead`),
* global preprocessing (`simpleShadow`, `incBuild`, `X`-edge extraction, component BFS),
* per-component induced subgraph build + `incBuild` + `folioApexPrepareSweep` + `folioApexSweepLoop`
  + `folioApexCompFinish` summed across all `r ≤ N` components (using `∑ n_i ≤ (a + 1) * N`,
  `∑ m_i ≤ (a^2 + 2) * N`, `n_i ≤ a + N`, `m_i ≤ a^2 + N`),
* at most one `folioApexMarkerExit` call, and
* completion gluing `folioApexGlueAnswer`. -/
noncomputable def folioApexBudget
    (c_dyn : ℕ × ℕ × List ℕ → ℕ) (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (q : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let p := q.1
  let a := q.2.1
  let d := q.2.2
  let kDyn := folioApexWidth p a d
  let c0 := c_dyn (kDyn, a + 1, (folioApexFormula p a d).encode)
  let cwt := C_wt kDyn
  let nMax := a + N
  let mMax := a * a + N
  let sumScale := a * a + a + 4
  let dynStep := dynAmortizedCost c0 (nMax + 1) + c0 + 150
  -- Summed dynamic sweep space + cost over all `r ≤ N` components:
  let sweepTot := 4 * (c0 * (sumScale * N + 2) + (4 * sumScale * N + 8) * dynStep)
  -- Summed `WidthTest` space + cost across all `r ≤ N` components (`folioApexCompFinish`) + gluing:
  let compWtTot := cwt * (sumScale * N + 2)
  let glueTot := (a + 2) * (100 * compWtTot + 500 * (N + a + 2))
  -- Single optional `folioApexMarkerExit` space + cost:
  let markTot :=
    folioApexMarkerExitSpace C_wt C_bq N nMax mMax p kDyn +
    folioApexMarkerExitCost C_wt C_bq N N nMax mMax p kDyn
  -- Linear preprocessing, per-component build/order/sweep linear terms, and headroom:
  let linTot := 4000 * (sumScale * N + a * a + p * p + 2) + 200 * compWtTot + 20000
  folioApexParamOverhead q + sweepTot + glueTot + markTot + linTot

/-- Computable threshold `θ (p, a, d)` beyond which `folioApexBudget`, `folioApexWidthBound`, and
`folioApexBoundTime` all fit below `(N + 2) ^ dSpace`. Every single branch is tested exactly by
`folioApexFitsEntry`. -/
noncomputable def folioApexThreshold
    (θ_dyn : ℕ × ℕ × List ℕ → ℕ) (θ_wt : ℕ → ℕ) (θ_bq : ℕ × List ℕ → ℕ)
    (q : ℕ × ℕ × ℕ) : ℕ :=
  let p := q.1
  let a := q.2.1
  let d := q.2.2
  let kDyn := folioApexWidth p a d
  let kBq := widthTestBound kDyn
  max folioApexMinBase
    (max p
      (max a
        (max d
          (max (Nat.pair a d)
            (max (encodeTriple p a d)
              (max (folioApexWidthMinCap p a d)
                (max kBq
                  (max (folioApexWidthBound q)
                    (max (folioApexDynListMinCap p a d)
                      (max (folioApexBagListMinCap p)
                        (max (θ_dyn (kDyn, a + 1, (folioApexFormula p a d).encode) - 2)
                          (max (θ_wt kDyn)
                            (θ_bq (kBq, (apexGridBagFormula p).encode))))))))))))))

/-- Fixed polynomial space exponent for `folioApexFitsEntry`. -/
noncomputable def folioApexFitsDegree (d_dyn d_wt d_bq : ℕ) : ℕ :=
  2 * max d_dyn (max d_wt d_bq) + max 15 (Nat.log2 folioApexMinBase + 2)

/-- Fixed polynomial domination exponent for `folioApexBudget`, `folioApexWidthBound`,
`folioApexBoundTime` above `folioApexThreshold`. -/
def folioApexBudgetExp (e_dyn e_wt e_bq : ℕ) : ℕ :=
  2 * e_dyn + e_wt + e_bq + 25

/-- Almost-linear time bound of `folioApexFitsEntry`. -/
noncomputable def folioApexFitsCost
    (T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ) (T_wt : ℕ → ℕ → ℕ) (T_bq : ℕ × List ℕ → ℕ → ℕ)
    (q : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let p := q.1
  let a := q.2.1
  let d := q.2.2
  let kDyn := folioApexWidth p a d
  let kBq := widthTestBound kDyn
  let lD := (folioApexFormula p a d).encode.length
  let lB := (apexGridBagFormula p).encode.length
  10 * folioApexMinBase +
    evalCodeCappedCost N +
    emitCodeListCappedCost lD N +
    emitCodeListCappedCost lB N +
    T_dyn (kDyn, a + 1, (folioApexFormula p a d).encode) (N + 2) +
    T_wt kDyn N +
    T_bq (kBq, (apexGridBagFormula p).encode) N + 2000

/-! ## Section 2: Computability, `AlmostLinear`, and polynomial-above-threshold proofs -/

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext ⟨a, b⟩; exact max_def a b
  rw [Primrec₂, h]
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst

private lemma nat_size_le_self (n : ℕ) : Nat.size n ≤ n := by
  cases n with
  | zero => simp [Nat.size_zero]
  | succ m =>
    have hpos : 0 < Nat.size (m + 1) := Nat.size_pos.mpr (by wr_omega)
    have h1 : 2 ^ (Nat.size (m + 1) - 1) ≤ m + 1 := by
      by_contra hlt2; push Not at hlt2
      have := Nat.size_le.mpr hlt2; wr_omega
    have h2 : Nat.size (m + 1) - 1 < 2 ^ (Nat.size (m + 1) - 1) := Nat.lt_two_pow_self
    wr_omega

private lemma primrec_nat_size : Primrec Nat.size := by
  have hlen : Nat.size = fun n =>
      (List.range (n + 1)).foldl
        (fun acc k => if 0 < k ∧ 2 ^ (k - 1) ≤ n then acc + 1 else acc) 0 := by
    funext n
    have hfold : ∀ m, (List.range m).foldl
        (fun acc k => if 0 < k ∧ 2 ^ (k - 1) ≤ n then acc + 1 else acc) 0 =
        min (m - 1) (Nat.size n) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        cases m with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel]
          by_cases hlt : j < Nat.size n
          · have hpow : 2 ^ j ≤ n := by
              by_contra hlt2
              push Not at hlt2
              have := Nat.size_le.mpr hlt2
              wr_omega
            simp [hpow]; wr_omega
          · have hgt : ¬ 2 ^ j ≤ n := by
              have hlt2 : n < 2 ^ Nat.size n := Nat.lt_size_self n
              have hle2 : 2 ^ Nat.size n ≤ 2 ^ j := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              wr_omega
            simp [hgt]; wr_omega
    have hsz_le := nat_size_le_self n
    rw [hfold (n + 1)]; wr_omega
  rw [hlen]
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hrange : Primrec (fun n : ℕ => List.range (n + 1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  have h1 : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => 0 < p.2.2) :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)
  have h2 : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => 2 ^ (p.2.2 - 1) ≤ p.1) :=
    Primrec.nat_le.comp
      (hpow.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
      Primrec.fst
  have hstep : Primrec₂ (fun (n : ℕ) (p : ℕ × ℕ) =>
      if 0 < p.2 ∧ 2 ^ (p.2 - 1) ≤ n then p.1 + 1 else p.1) :=
    Primrec.ite (h1.and h2)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl hrange (Primrec.const 0) hstep

private lemma computable_evalCodeDoublingCost : Computable evalCodeDoublingCost := by
  unfold evalCodeDoublingCost evalStepCost
  have hK : Computable (fun m : ℕ => 2 * max 1 m) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (primrec_max.to_comp.comp (Computable.const 1) Computable.id)
  have hStep : Computable (fun m : ℕ => 110 * (Nat.size (2 * max 1 m) + 1) + 320) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 110)
        (Primrec.nat_add.to_comp.comp (primrec_nat_size.to_comp.comp hK) (Computable.const 1)))
      (Computable.const 320)
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) hK)
      (Primrec.nat_add.to_comp.comp hStep (Computable.const 120)))
    (Computable.const 400)

private lemma computable_folioApexWidth3 :
    Computable (fun q : ℕ × ℕ × ℕ => folioApexWidth q.1 q.2.1 q.2.2) :=
  computable_folioApexWidth

theorem folioApexWidthBound_computable : Computable folioApexWidthBound := by
  unfold folioApexWidthBound
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) computable_folioApexWidth3)
      (Computable.fst.comp Computable.snd))
    (Computable.const 2)

theorem folioApexBoundTime_computable : Computable folioApexBoundTime := by
  unfold folioApexBoundTime evalCodeDoublingSpace
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun q : ℕ × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hadd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := primrec_max.to_comp
  have hmW : Computable (fun q : ℕ × ℕ × ℕ => folioApexWidthMinCap q.1 q.2.1 q.2.2) := computable_folioApexWidthMinCap
  have hspW : Computable (fun q : ℕ × ℕ × ℕ => 4 + 10 * max 1 (folioApexWidthMinCap q.1 q.2.1 q.2.2)) :=
    hadd.comp (Computable.const 4) (hmul.comp (Computable.const 10) (hmax.comp (Computable.const 1) hmW))
  have hctW : Computable (fun q : ℕ × ℕ × ℕ => evalCodeDoublingCost (folioApexWidthMinCap q.1 q.2.1 q.2.2)) :=
    computable_evalCodeDoublingCost.comp hmW
  have hpad : Computable (fun q : ℕ × ℕ × ℕ => encodeTriple q.1 q.2.1 q.2.2) := primrec_encodeTriple.to_comp
  exact hadd.comp
    (hadd.comp
      (hadd.comp
        (hadd.comp
          (hadd.comp
            (hadd.comp
              (hadd.comp (hadd.comp (Computable.const folioApexMinBase) h1) h2) h3) hpad) hspW) hctW)
      (Computable.const (10 * (codeArr folioApexWidthCode).length)))
    (Computable.const 500)

private lemma computable_folioApexFormula_encode' :
    Computable (fun q : ℕ × ℕ × ℕ => (folioApexFormula q.1 q.2.1 q.2.2).encode) :=
  computable_folioApexFormula_encode

private lemma computable_apexGridBagFormula_encode' :
    Computable (fun q : ℕ × ℕ × ℕ => (apexGridBagFormula q.1).encode) :=
  computable_apexGridBagFormula_encode.comp Computable.fst

private lemma computable_folioApexParamOverhead : Computable folioApexParamOverhead := by
  unfold folioApexParamOverhead emitCodeListDoublingSpace emitCodeListDoublingCost evalCodeDoublingSpace
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun q : ℕ × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hadd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := primrec_max.to_comp
  have hpad : Computable (fun q : ℕ × ℕ × ℕ => encodeTriple q.1 q.2.1 q.2.2) := primrec_encodeTriple.to_comp
  have hkBq : Computable folioApexKBq := by
    unfold folioApexKBq widthTestBound
    exact hmul.comp (Computable.const 3) (hadd.comp computable_folioApexWidth3 (Computable.const 1))
  have hmW := computable_folioApexWidthMinCap
  have hmD := computable_folioApexDynListMinCap
  have hmB : Computable (fun q : ℕ × ℕ × ℕ => folioApexBagListMinCap q.1) := computable_folioApexBagListMinCap.comp h1
  have hlD : Computable (fun q : ℕ × ℕ × ℕ => (folioApexFormula q.1 q.2.1 q.2.2).encode.length) :=
    Primrec.list_length.to_comp.comp computable_folioApexFormula_encode'
  have hlB : Computable (fun q : ℕ × ℕ × ℕ => (apexGridBagFormula q.1).encode.length) :=
    Primrec.list_length.to_comp.comp computable_apexGridBagFormula_encode'
  have hsp : ∀ {f : ℕ × ℕ × ℕ → ℕ}, Computable f → Computable (fun q => 4 + 10 * max 1 (f q)) := fun hf =>
    hadd.comp (Computable.const 4) (hmul.comp (Computable.const 10) (hmax.comp (Computable.const 1) hf))
  have hctD : Computable (fun q : ℕ × ℕ × ℕ =>
      ((folioApexDynCodeFn (encodeTriple q.1 q.2.1 q.2.2)).length + 1) *
        (evalCodeDoublingCost (folioApexDynListMinCap q.1 q.2.1 q.2.2) + 120) + 120) :=
    hadd.comp
      (hmul.comp
        (hadd.comp (Primrec.list_length.to_comp.comp (computable_folioApexDynCodeFn.comp hpad)) (Computable.const 1))
        (hadd.comp (computable_evalCodeDoublingCost.comp hmD) (Computable.const 120)))
      (Computable.const 120)
  have hctB : Computable (fun q : ℕ × ℕ × ℕ =>
      ((folioApexBagCodeFn q.1).length + 1) *
        (evalCodeDoublingCost (folioApexBagListMinCap q.1) + 120) + 120) :=
    hadd.comp
      (hmul.comp
        (hadd.comp (Primrec.list_length.to_comp.comp (computable_folioApexBagCodeFn.comp h1)) (Computable.const 1))
        (hadd.comp (computable_evalCodeDoublingCost.comp hmB) (Computable.const 120)))
      (Computable.const 120)
  have hspW := hsp hmW
  have hctW := computable_evalCodeDoublingCost.comp hmW
  have hspD := hsp hmD
  have hspB := hsp hmB
  exact hadd.comp
    (hadd.comp
      (hadd.comp
        (hadd.comp
          (hadd.comp
            (hadd.comp
              (hadd.comp
                (hadd.comp
                  (hadd.comp
                    (hadd.comp
                      (hadd.comp
                        (hadd.comp
                          (hadd.comp
                            (hadd.comp
                              (hadd.comp (Computable.const (20 * folioApexMinBase)) h1) h2) h3) hpad)
                        folioApexWidthBound_computable) hkBq) hspW) hctW) hlD) hspD) hctD) hlB) hspB) hctB)
    (Computable.const 5000)

theorem folioApexThreshold_computable
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    (hθ_dyn : Computable θ_dyn) (hθ_wt : Computable θ_wt) (hθ_bq : Computable θ_bq) :
    Computable (folioApexThreshold θ_dyn θ_wt θ_bq) := by
  unfold folioApexThreshold
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun q : ℕ × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := primrec_max.to_comp
  have hkDyn := computable_folioApexWidth3
  have hkBq : Computable (fun q : ℕ × ℕ × ℕ => widthTestBound (folioApexWidth q.1 q.2.1 q.2.2)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 3)
      (Primrec.nat_add.to_comp.comp hkDyn (Computable.const 1))
  have hpairAD : Computable (fun q : ℕ × ℕ × ℕ => Nat.pair q.2.1 q.2.2) :=
    (Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)).to_comp.comp h2 h3
  have hdynT : Computable (fun q : ℕ × ℕ × ℕ =>
      θ_dyn (folioApexWidth q.1 q.2.1 q.2.2, q.2.1 + 1, (folioApexFormula q.1 q.2.1 q.2.2).encode) - 2) :=
    Primrec.nat_sub.to_comp.comp
      (hθ_dyn.comp (Computable.pair hkDyn
        (Computable.pair (Primrec.nat_add.to_comp.comp h2 (Computable.const 1))
          computable_folioApexFormula_encode')))
      (Computable.const 2)
  have hwtT : Computable (fun q : ℕ × ℕ × ℕ => θ_wt (folioApexWidth q.1 q.2.1 q.2.2)) :=
    hθ_wt.comp hkDyn
  have hbqT : Computable (fun q : ℕ × ℕ × ℕ =>
      θ_bq (widthTestBound (folioApexWidth q.1 q.2.1 q.2.2), (apexGridBagFormula q.1).encode)) :=
    hθ_bq.comp (Computable.pair hkBq computable_apexGridBagFormula_encode')
  exact hmax.comp (Computable.const folioApexMinBase)
    (hmax.comp h1
      (hmax.comp h2
        (hmax.comp h3
          (hmax.comp hpairAD
            (hmax.comp primrec_encodeTriple.to_comp
              (hmax.comp computable_folioApexWidthMinCap
                (hmax.comp hkBq
                  (hmax.comp folioApexWidthBound_computable
                    (hmax.comp computable_folioApexDynListMinCap
                      (hmax.comp (computable_folioApexBagListMinCap.comp h1)
                        (hmax.comp hdynT (hmax.comp hwtT hbqT))))))))))))

/-- `N * (Nat.size N + 1)` is `AlmostLinear` in `N`. -/
private lemma almostLinear_mul_size {α : Type*} [Primcodable α] :
    AlmostLinear (fun (_ : α) N => N * (Nat.size N + 1)) := by
  refine ⟨fun _ k => 4 * (k + 1) + 1, ?_, fun _ N k => ?_⟩
  · exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
      (Computable.const 1)
  · have h2pow : ((2 : ℝ) ^ (Nat.size N : ℝ)) ≤ 2 * ((N : ℝ) + 2) := by
      have hnat : 2 ^ Nat.size N ≤ 2 * (N + 2) := by
        cases hN : N with
        | zero => simp [Nat.size_zero]
        | succ m =>
          have hpos : 0 < Nat.size (m + 1) := Nat.size_pos.mpr (by wr_omega)
          have hle : 2 ^ (Nat.size (m + 1) - 1) ≤ m + 1 := by
            by_contra hlt2; push Not at hlt2
            have := Nat.size_le.mpr hlt2; wr_omega
          have hpow : 2 ^ Nat.size (m + 1) = 2 * 2 ^ (Nat.size (m + 1) - 1) := by
            conv_lhs => rw [show Nat.size (m + 1) = (Nat.size (m + 1) - 1) + 1 by wr_omega, pow_succ]
            ring
          wr_omega
      rw [Real.rpow_natCast]
      exact_mod_cast hnat
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx_le_2pow : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (2 : ℝ) ^ x := fun x hx => by
      have hexp : x * Real.log 2 + 1 ≤ Real.exp (x * Real.log 2) :=
        Real.add_one_le_exp (x * Real.log 2)
      have hrw : Real.exp (x * Real.log 2) = (2 : ℝ) ^ x := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hrw] at hexp
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; wr_linarith
      wr_nlinarith
    have hsz : (Nat.size N : ℝ) ≤ (4 * ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      have hx := hx_le_2pow ((Nat.size N : ℝ) / ((k : ℝ) + 1)) (by positivity)
      have hmul : (Nat.size N : ℝ) ≤ (2 * ((k : ℝ) + 1)) * (2 : ℝ) ^ ((Nat.size N : ℝ) / ((k : ℝ) + 1)) := by
        have h1 := mul_le_mul_of_nonneg_right hx (le_of_lt hk1)
        rw [div_mul_cancel₀ _ (ne_of_gt hk1)] at h1
        wr_linarith
      have hrp : (2 : ℝ) ^ ((Nat.size N : ℝ) / ((k : ℝ) + 1)) ≤ 2 * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
        calc (2 : ℝ) ^ ((Nat.size N : ℝ) / ((k : ℝ) + 1))
            = ((2 : ℝ) ^ (Nat.size N : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
          _ ≤ (2 * ((N : ℝ) + 2)) ^ (1 / ((k : ℝ) + 1)) :=
              Real.rpow_le_rpow (by positivity) h2pow (by positivity)
          _ = (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ 2 * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
              have h2r : (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ 2 := by
                have hexp1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one hk1]; wr_linarith [Nat.cast_nonneg (α := ℝ) k]
                calc (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
                  _ = 2 := Real.rpow_one _
              exact mul_le_mul_of_nonneg_right h2r (by positivity)
      wr_nlinarith
    have hrpow1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) :=
      Real.one_le_rpow (by wr_linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have hsplit : ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) =
        ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      rw [Real.rpow_add (by wr_linarith [Nat.cast_nonneg (α := ℝ) N]), Real.rpow_one]
    rw [hsplit]
    push_cast
    have hNle : (N : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith
    have h1 : (Nat.size N : ℝ) + 1 ≤ (4 * ((k : ℝ) + 1) + 1) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      wr_nlinarith
    calc (N : ℝ) * ((Nat.size N : ℝ) + 1)
        ≤ ((N : ℝ) + 2) * ((4 * ((k : ℝ) + 1) + 1) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) :=
          mul_le_mul hNle h1 (by positivity) (by positivity)
      _ = (4 * ((k : ℝ) + 1) + 1) * (((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) := by ring

set_option maxHeartbeats 600000 in
theorem folioApexBudget_almostLinear
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (hc_dyn : Computable c_dyn) (hC_wt : Computable C_wt) (hC_bq : Computable C_bq) :
    AlmostLinear (folioApexBudget c_dyn C_wt C_bq) := by
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hadd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hkDyn := computable_folioApexWidth3
  have hkBq : Computable (fun q : ℕ × ℕ × ℕ => widthTestBound (folioApexWidth q.1 q.2.1 q.2.2)) :=
    hmul.comp (Computable.const 3) (hadd.comp hkDyn (Computable.const 1))
  have hc0 : Computable (fun q : ℕ × ℕ × ℕ =>
      c_dyn (folioApexWidth q.1 q.2.1 q.2.2, q.2.1 + 1, (folioApexFormula q.1 q.2.1 q.2.2).encode)) :=
    hc_dyn.comp (Computable.pair hkDyn
      (Computable.pair (hadd.comp h2 (Computable.const 1)) computable_folioApexFormula_encode'))
  have hcwt : Computable (fun q : ℕ × ℕ × ℕ => C_wt (folioApexWidth q.1 q.2.1 q.2.2)) :=
    hC_wt.comp hkDyn
  have hcbq : Computable (fun q : ℕ × ℕ × ℕ =>
      C_bq (widthTestBound (folioApexWidth q.1 q.2.1 q.2.2), (apexGridBagFormula q.1).encode)) :=
    hC_bq.comp (Computable.pair hkBq computable_apexGridBagFormula_encode')
  have hsumScale : Computable (fun q : ℕ × ℕ × ℕ => q.2.1 * q.2.1 + q.2.1 + 4) :=
    hadd.comp (hadd.comp (hmul.comp h2 h2) h2) (Computable.const 4)
  -- `dynTotalSpace (c0 q) (1 * M + 1) (1 * M + 1)` scaled by `M = N + a` and multiplied by `4 * sumScale`
  have hdyn_base : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun M =>
      dynTotalSpace (c_dyn (folioApexWidth q.1 q.2.1 q.2.2, q.2.1 + 1, (folioApexFormula q.1 q.2.1 q.2.2).encode))
        (1 * M + 1) (1 * M + 1)) :=
    dynTotalSpace_almostLinear hc0 1 1 1 1
  have hdyn_shift : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun N =>
      dynTotalSpace (c_dyn (folioApexWidth q.1 q.2.1 q.2.2, q.2.1 + 1, (folioApexFormula q.1 q.2.1 q.2.2).encode))
        (1 * (1 * N + q.2.1) + 1) (1 * (1 * N + q.2.1) + 1)) :=
    hdyn_base.comp_size_linear (Computable.const 1) h2
  have hmul_fac : Computable (fun q : ℕ × ℕ × ℕ => 32 * (q.2.1 * q.2.1 + q.2.1 + 4)) :=
    hmul.comp (Computable.const 32) hsumScale
  have hdyn_scaled := hdyn_shift.mul_left hmul_fac
  -- Bound the linear part of `folioApexBudget` directly as `A q * N + B q`
  let A (q : ℕ × ℕ × ℕ) : ℕ :=
    let p := q.1; let a := q.2.1; let d := q.2.2
    let kDyn := folioApexWidth p a d
    let kBq := widthTestBound kDyn
    let cwt := C_wt kDyn
    let cbq := C_bq (kBq, (apexGridBagFormula p).encode)
    let ss := a * a + a + 4
    7000 * ss + (a + 2) * (100 * cwt * ss + 500) + 1000 * cwt * ss +
      10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 2000
  let B (q : ℕ × ℕ × ℕ) : ℕ :=
    let p := q.1; let a := q.2.1; let d := q.2.2
    let kDyn := folioApexWidth p a d
    let kBq := widthTestBound kDyn
    let cwt := C_wt kDyn
    let cbq := C_bq (kBq, (apexGridBagFormula p).encode)
    let ss := a * a + a + 4
    folioApexParamOverhead q + 6000 * (a * a + p * p + 2) + (a + 2) * (200 * cwt + 500 * (a + 2)) +
      1000 * cwt * (a * a + 2 * a + 4) +
      10 * cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) +
      20 * (p * p + 1) * (a + 4) + 2000 * (a * a + a + p * p + 10) + 50000
  have hA : Computable A := by
    unfold A
    have hss := hsumScale
    have ha2 := hadd.comp h2 (Computable.const 2)
    have hpp1 := hadd.comp (hmul.comp h1 h1) (Computable.const 1)
    exact hadd.comp
      (hadd.comp
        (hadd.comp
          (hadd.comp
            (hadd.comp (hmul.comp (Computable.const 7000) hss)
              (hmul.comp ha2 (hadd.comp (hmul.comp (hmul.comp (Computable.const 100) hcwt) hss) (Computable.const 500))))
            (hmul.comp (hmul.comp (Computable.const 1000) hcwt) hss))
          (hmul.comp (hmul.comp (Computable.const 10) hcbq)
            (hadd.comp (Computable.const 3) (hmul.comp (Computable.const 3) hcwt))))
        (hmul.comp (Computable.const 20) hpp1))
      (Computable.const 2000)
  have hB : Computable B := by
    unfold B
    have haa := hmul.comp h2 h2
    have hpp := hmul.comp h1 h1
    have ha2 := hadd.comp h2 (Computable.const 2)
    have hpp1 := hadd.comp hpp (Computable.const 1)
    have h2a := hmul.comp (Computable.const 2) h2
    have h1' := hadd.comp computable_folioApexParamOverhead
      (hmul.comp (Computable.const 6000) (hadd.comp (hadd.comp haa hpp) (Computable.const 2)))
    have h2' := hmul.comp ha2 (hadd.comp (hmul.comp (Computable.const 200) hcwt) (hmul.comp (Computable.const 500) ha2))
    have h3' := hmul.comp (hmul.comp (Computable.const 1000) hcwt) (hadd.comp (hadd.comp haa h2a) (Computable.const 4))
    have h4' := hmul.comp (hmul.comp (Computable.const 10) hcbq)
      (hadd.comp (hadd.comp (hadd.comp h2a haa) (hmul.comp hcwt (hadd.comp (hadd.comp h2a haa) (Computable.const 2)))) (Computable.const 4))
    have h5' := hmul.comp (hmul.comp (Computable.const 20) hpp1) (hadd.comp h2 (Computable.const 4))
    have h6' := hmul.comp (Computable.const 2000)
      (hadd.comp (hadd.comp (hadd.comp haa h2) hpp) (Computable.const 10))
    exact hadd.comp (hadd.comp (hadd.comp (hadd.comp (hadd.comp (hadd.comp h1' h2') h3') h4') h5') h6')
      (Computable.const 50000)
  have hlin := AlmostLinear.linear hA hB
  refine AlmostLinear.of_le (T₂ := fun q N =>
      32 * (q.2.1 * q.2.1 + q.2.1 + 4) *
        dynTotalSpace (c_dyn (folioApexWidth q.1 q.2.1 q.2.2, q.2.1 + 1, (folioApexFormula q.1 q.2.1 q.2.2).encode))
          (1 * (1 * N + q.2.1) + 1) (1 * (1 * N + q.2.1) + 1) +
      (A q * N + B q)) (fun ⟨p, a, d⟩ N => ?_) (hdyn_scaled.add hlin)
  dsimp only [folioApexBudget, A, B, folioApexMarkerExitSpace, folioApexMarkerExitCost, folioApexExtractQuotSpace, witnessBound]
  wr_set kDyn := folioApexWidth p a d
  wr_set kBq := widthTestBound kDyn
  wr_set c0 := c_dyn (kDyn, a + 1, (folioApexFormula p a d).encode)
  wr_set cwt := C_wt kDyn
  wr_set cbq := C_bq (kBq, (apexGridBagFormula p).encode)
  wr_set ss := a * a + a + 4
  wr_set dA := dynAmortizedCost c0 (a + N + 1)
  have h1m : 1 * (1 * N + a) + 1 = a + N + 1 := by wr_omega
  rw [h1m]
  unfold dynTotalSpace
  have hss1 : 1 ≤ ss := by dsimp [ss]; wr_omega
  have hsw_tot :
      4 * (c0 * (ss * N + 2) + (4 * ss * N + 8) * (dA + c0 + 150)) ≤
        32 * ss * (c0 * (a + N + 1 + 1) + (a + N + 1) * (dA + c0 + 1)) +
        (2400 * ss * N + 5000) := by
    have h1a : 4 * (ss * N + 2) ≤ 32 * ss * (a + N + 1 + 1) := by wr_nlinarith
    have h1' : 4 * (c0 * (ss * N + 2)) ≤ 32 * ss * (c0 * (a + N + 1 + 1)) := by
      calc 4 * (c0 * (ss * N + 2)) = c0 * (4 * (ss * N + 2)) := by ring
        _ ≤ c0 * (32 * ss * (a + N + 1 + 1)) := Nat.mul_le_mul_left c0 h1a
        _ = 32 * ss * (c0 * (a + N + 1 + 1)) := by ring
    have h2a : 4 * (4 * ss * N + 8) ≤ 32 * ss * (a + N + 1) := by wr_nlinarith
    have h2' : 4 * ((4 * ss * N + 8) * (dA + c0 + 1)) ≤ 32 * ss * ((a + N + 1) * (dA + c0 + 1)) := by
      calc 4 * ((4 * ss * N + 8) * (dA + c0 + 1)) = (4 * (4 * ss * N + 8)) * (dA + c0 + 1) := by ring
        _ ≤ (32 * ss * (a + N + 1)) * (dA + c0 + 1) := Nat.mul_le_mul_right _ h2a
        _ = 32 * ss * ((a + N + 1) * (dA + c0 + 1)) := by ring
    have h3' : 4 * ((4 * ss * N + 8) * 149) ≤ 2400 * ss * N + 5000 := by wr_nlinarith
    have h4' : 4 * (c0 * (ss * N + 2) + (4 * ss * N + 8) * (dA + c0 + 150)) =
        4 * (c0 * (ss * N + 2)) + 4 * ((4 * ss * N + 8) * (dA + c0 + 1)) + 4 * ((4 * ss * N + 8) * 149) := by ring
    have h5' : 32 * ss * (c0 * (a + N + 1 + 1) + (a + N + 1) * (dA + c0 + 1)) =
        32 * ss * (c0 * (a + N + 1 + 1)) + 32 * ss * ((a + N + 1) * (dA + c0 + 1)) := by ring
    wr_omega
  -- Marker exit term bound
  wr_set wtM := cwt * (2 * (a + N) + (a * a + N) + 2)
  wr_set bqInM := 2 * (a + N) + (a * a + N) + wtM + 2
  have hwtM : wtM = cwt * (3 * N) + cwt * (2 * a + a * a + 2) := by dsimp [wtM]; ring
  have hbqM : cbq * bqInM = cbq * (3 + 3 * cwt) * N + cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 2) := by
    dsimp [bqInM, wtM]; ring
  have hpp_mul : 4 * p * p = 4 * (p * p) := Nat.mul_assoc ..
  have h550_mul : 550 * p * p = 550 * (p * p) := Nat.mul_assoc ..
  have hwitM : (p * p + 1) + 1 + (p * p + 1) * (a + N + 1) + 1 ≤
      (p * p + 1) * N + (p * p + 1) * (a + 3) + 1 := by wr_nlinarith
  have hmark :
      (5 + (6 + 5 * (a + N) + 2 * (a * a + N)) + wtM + (4 + 3 * wtM) + (a * a + N + (a + N)) +
        ((p * p + 1) + 1 + (p * p + 1) * (a + N + 1) + 0 + 1) + (1 + cbq * bqInM) +
        (p * p + 1 + 1) + (a + N + 1) + (a + N) + N + (2 * (a + N) + 4 * p * p + 6)) +
      (35 * N + 220 * N + 850 * (a + N) + 250 * (a * a + N) + 125 * wtM + (1 + cbq * bqInM) +
        550 * p * p + 2500) ≤
      (10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 1500) * N +
      (500 * cwt * (ss * N) + 500 * cwt * (a * a + 2 * a + 4)) +
      10 * cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) +
      20 * (p * p + 1) * (a + 4) +
      2000 * (a * a + a + p * p + 10) := by
    have hwt_bound : 129 * wtM ≤ 500 * cwt * (ss * N) + 500 * cwt * (a * a + 2 * a + 4) := by
      have ha1 : 129 * (3 * N) ≤ 500 * (ss * N) := by
        calc 129 * (3 * N) = 387 * N := by ring
          _ ≤ (500 * ss) * N := Nat.mul_le_mul_right N (by wr_omega)
          _ = 500 * (ss * N) := by ring
      have ha2 : 129 * (2 * a + a * a + 2) ≤ 500 * (a * a + 2 * a + 4) := by wr_omega
      calc 129 * wtM = cwt * (129 * (3 * N) + 129 * (2 * a + a * a + 2)) := by rw [hwtM]; ring
        _ ≤ cwt * (500 * (ss * N) + 500 * (a * a + 2 * a + 4)) := Nat.mul_le_mul_left cwt (Nat.add_le_add ha1 ha2)
        _ = 500 * cwt * (ss * N) + 500 * cwt * (a * a + 2 * a + 4) := by ring
    have hbq_bound : 2 * (1 + cbq * bqInM) ≤
        10 * cbq * (3 + 3 * cwt) * N + 10 * cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) + 2 := by
      have h1 : cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 2) ≤
          cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) := Nat.mul_le_mul_left cbq (by wr_omega)
      have h2 : 10 * cbq * (3 + 3 * cwt) * N = 10 * (cbq * (3 + 3 * cwt) * N) := by ring
      have h3 : 10 * cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) =
          10 * (cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4)) := by ring
      rw [hbqM]; wr_omega
    have hlin_m :
        (5 + (6 + 5 * (a + N) + 2 * (a * a + N)) + 4 + (a * a + N + (a + N)) +
          (p * p + 1 + 1) + (a + N + 1) + (a + N) + N + (2 * (a + N) + 4 * p * p + 6)) +
        (35 * N + 220 * N + 850 * (a + N) + 250 * (a * a + N) + 550 * p * p + 2500) + 10 ≤
        1500 * N + 2000 * (a * a + a + p * p + 10) := by
      rw [hpp_mul, h550_mul]; wr_omega
    have hrhs_m : (10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 1500) * N =
        10 * cbq * (3 + 3 * cwt) * N + 20 * (p * p + 1) * N + 1500 * N := by ring
    have hpp_n : (p * p + 1) * N ≤ 20 * (p * p + 1) * N := by
      have : 20 * (p * p + 1) * N = 20 * ((p * p + 1) * N) := by ring
      wr_omega
    have hpp_a : (p * p + 1) * (a + 3) + 1 ≤ 20 * (p * p + 1) * (a + 4) := by
      have h1 : (p * p + 1) * (a + 3) ≤ (p * p + 1) * (a + 4) := Nat.mul_le_mul_left _ (by wr_omega)
      have h2 : 1 ≤ (p * p + 1) * (a + 4) := Nat.mul_pos (by wr_omega) (by wr_omega)
      have h3 : 20 * (p * p + 1) * (a + 4) = 20 * ((p * p + 1) * (a + 4)) := by ring
      wr_omega
    wr_linarith only [hwt_bound, hbq_bound, hlin_m, hrhs_m, hpp_n, hpp_a, hwitM]
  have hglue :
      (a + 2) * (100 * (cwt * (ss * N + 2)) + 500 * (N + a + 2)) ≤
        (a + 2) * (100 * cwt * ss + 500) * N + (a + 2) * (200 * cwt + 500 * (a + 2)) := by
    have heq : (a + 2) * (100 * (cwt * (ss * N + 2)) + 500 * (N + a + 2)) =
        (a + 2) * (100 * cwt * ss + 500) * N + (a + 2) * (200 * cwt + 500 * (a + 2)) := by ring
    wr_linarith only [heq]
  have hcompwt : 200 * (cwt * (ss * N + 2)) ≤ 500 * cwt * ss * N + 500 * cwt * (a * a + 2 * a + 4) := by
    have h1 : 200 * (ss * N + 2) ≤ 500 * (ss * N) + 500 * (a * a + 2 * a + 4) := by
      wr_linarith only [Nat.zero_le (ss * N), Nat.zero_le (a * a), Nat.zero_le a]
    calc 200 * (cwt * (ss * N + 2)) = cwt * (200 * (ss * N + 2)) := by ring
      _ ≤ cwt * (500 * (ss * N) + 500 * (a * a + 2 * a + 4)) := Nat.mul_le_mul_left cwt h1
      _ = 500 * cwt * ss * N + 500 * cwt * (a * a + 2 * a + 4) := by ring
  have hlin_rest :
      (2400 * ss * N + 5000) + 4000 * (ss * N + a * a + p * p + 2) + 20000 ≤
        7000 * ss * N + 6000 * (a * a + p * p + 2) + 50000 := by
    wr_linarith only [Nat.zero_le (ss * N), Nat.zero_le (a * a), Nat.zero_le (p * p)]
  have hA_exp :
      (7000 * ss + (a + 2) * (100 * cwt * ss + 500) + 1000 * cwt * ss +
        10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 2000) * N =
      7000 * ss * N + (a + 2) * (100 * cwt * ss + 500) * N +
      (500 * cwt * (ss * N) + 500 * cwt * ss * N) +
      (10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 1500) * N + 500 * N := by ring
  wr_linarith only [hsw_tot, hmark, hglue, hcompwt, hlin_rest, hA_exp, Nat.zero_le N]

theorem folioApexFitsCost_almostLinear
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    (hT_dyn : AlmostLinear T_dyn) (hT_wt : AlmostLinear T_wt) (hT_bq : AlmostLinear T_bq) :
    AlmostLinear (folioApexFitsCost T_dyn T_wt T_bq) := by
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have hkDyn := computable_folioApexWidth3
  have hkBq : Computable (fun q : ℕ × ℕ × ℕ => widthTestBound (folioApexWidth q.1 q.2.1 q.2.2)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 3)
      (Primrec.nat_add.to_comp.comp hkDyn (Computable.const 1))
  have hlD : Computable (fun q : ℕ × ℕ × ℕ => (folioApexFormula q.1 q.2.1 q.2.2).encode.length + 1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.list_length.to_comp.comp computable_folioApexFormula_encode') (Computable.const 1)
  have hlB : Computable (fun q : ℕ × ℕ × ℕ => (apexGridBagFormula q.1).encode.length + 1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.list_length.to_comp.comp computable_apexGridBagFormula_encode') (Computable.const 1)
  have heval : AlmostLinear (fun (_ : ℕ × ℕ × ℕ) N => evalCodeCappedCost N + 160) := by
    refine AlmostLinear.of_le (T₂ := fun _ N => 110 * (N * (Nat.size N + 1)) + (395 * N + 280))
      (fun _ N => by unfold evalCodeCappedCost evalStepCost; wr_nlinarith) ?_
    exact (almostLinear_mul_size.const_mul 110).add (AlmostLinear.linear_nat 395 280)
  have hcapD : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun N =>
      emitCodeListCappedCost (folioApexFormula q.1 q.2.1 q.2.2).encode.length N) := by
    unfold emitCodeListCappedCost
    exact (heval.mul_left hlD).add (AlmostLinear.const 120)
  have hcapB : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun N =>
      emitCodeListCappedCost (apexGridBagFormula q.1).encode.length N) := by
    unfold emitCodeListCappedCost
    exact (heval.mul_left hlB).add (AlmostLinear.const 120)
  have hdynF : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun N =>
      T_dyn (folioApexWidth q.1 q.2.1 q.2.2, q.2.1 + 1, (folioApexFormula q.1 q.2.1 q.2.2).encode) (1 * N + 2)) :=
    (hT_dyn.comp_param (Computable.pair hkDyn
      (Computable.pair (Primrec.nat_add.to_comp.comp h2 (Computable.const 1))
        computable_folioApexFormula_encode'))).comp_size_linear (Computable.const 1) (Computable.const 2)
  have hwtF : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun N => T_wt (folioApexWidth q.1 q.2.1 q.2.2) N) :=
    hT_wt.comp_param hkDyn
  have hbqF : AlmostLinear (fun q : ℕ × ℕ × ℕ => fun N =>
      T_bq (widthTestBound (folioApexWidth q.1 q.2.1 q.2.2), (apexGridBagFormula q.1).encode) N) :=
    hT_bq.comp_param (Computable.pair hkBq computable_apexGridBagFormula_encode')
  unfold folioApexFitsCost
  refine AlmostLinear.of_le (fun q N => by simp only [Nat.one_mul]; wr_omega)
    (((((((AlmostLinear.const (10 * folioApexMinBase)).add heval).add hcapD).add hcapB).add hdynF).add hwtF).add
      (hbqF.add (AlmostLinear.const 2000)))

/-! ### Polynomial domination above `folioApexThreshold` -/

private lemma dynAmortizedCost_mono {c n m : ℕ} (h : n ≤ m) :
    dynAmortizedCost c n ≤ dynAmortizedCost c m := by
  apply Nat.ceil_mono
  unfold dynBoundReal
  have hlog : dynLog n ≤ dynLog m := by
    unfold dynLog
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr)
  have h1n : (1 : ℝ) ≤ dynLog n := one_le_dynLog n
  have h1m : (1 : ℝ) ≤ dynLog m := one_le_dynLog m
  have hsqrt : Real.sqrt (dynLog n) ≤ Real.sqrt (dynLog m) := Real.sqrt_le_sqrt hlog
  have hlog2 : Real.logb 2 (2 + dynLog n) ≤ Real.logb 2 (2 + dynLog m) :=
    Real.logb_le_logb_of_le (by norm_num) (by wr_linarith) (by wr_linarith)
  have hlog2_nn : (0 : ℝ) ≤ Real.logb 2 (2 + dynLog n) :=
    Real.logb_nonneg (by norm_num) (by wr_linarith)
  have hexp : (c : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) ≤
      (c : ℝ) * Real.sqrt (dynLog m) * Real.logb 2 (2 + dynLog m) := by
    gcongr
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (Nat.cast_nonneg c)

set_option maxHeartbeats 800000 in
/-- Above `folioApexThreshold`, `folioApexBudget`, `folioApexWidthBound`, and `folioApexBoundTime`
are all bounded by `(N + 2) ^ folioApexBudgetExp e_dyn e_wt e_bq`. -/
theorem folioApexBudget_le_pow
    {c_dyn θ_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt θ_wt : ℕ → ℕ} {C_bq θ_bq : ℕ × List ℕ → ℕ}
    {e_dyn e_wt e_bq : ℕ}
    (hc_dyn : ∀ k nc code N, θ_dyn (k, nc, code) ≤ N →
      c_dyn (k, nc, code) * (N + 1) ≤ (N + 2) ^ e_dyn ∧
      dynAmortizedCost (c_dyn (k, nc, code)) N ≤ (N + 2) ^ e_dyn)
    (hC_wt : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ e_wt)
    (hC_bq : ∀ k code N, θ_bq (k, code) ≤ N → C_bq (k, code) * (N + 1) ≤ (N + 2) ^ e_bq)
    (p a d N : ℕ) (hN : folioApexThreshold θ_dyn θ_wt θ_bq (p, a, d) ≤ N) :
    folioApexBudget c_dyn C_wt C_bq (p, a, d) N ≤ (N + 2) ^ folioApexBudgetExp e_dyn e_wt e_bq ∧
    folioApexWidthBound (p, a, d) ≤ (N + 2) ^ folioApexBudgetExp e_dyn e_wt e_bq ∧
    folioApexBoundTime (p, a, d) ≤ (N + 2) ^ folioApexBudgetExp e_dyn e_wt e_bq := by
  wr_set M := N + 2
  have hM_def : M = N + 2 := rfl
  simp only [folioApexThreshold, max_le_iff] at hN
  obtain ⟨hmb, hpN, haN, hdN, hpairN, hpadN, hmWN, hkBqN, hwBN, hmDN, hmBN, hθD, hθW, hθB⟩ := hN
  have h2000 : 2000 ≤ N := le_trans (le_max_left _ _) hmb
  have hM2002 : 2002 ≤ M := by wr_omega
  have hM_pos : 1 ≤ M := by wr_omega
  wr_set kDyn := folioApexWidth p a d
  wr_set kBq := widthTestBound kDyn
  wr_set c0 := c_dyn (kDyn, a + 1, (folioApexFormula p a d).encode)
  wr_set cwt := C_wt kDyn
  wr_set cbq := C_bq (kBq, (apexGridBagFormula p).encode)
  have hθD_big : θ_dyn (kDyn, a + 1, (folioApexFormula p a d).encode) ≤ a + N + 2 := by wr_omega
  have ⟨hc0_b, hda_b⟩ := hc_dyn kDyn (a + 1) (folioApexFormula p a d).encode (a + N + 2) hθD_big
  have hwt_b := hC_wt kDyn N hθW
  have hbq_b := hC_bq kBq (apexGridBagFormula p).encode N hθB
  have hc0_le : c0 ≤ (2 * M) ^ e_dyn := by
    have h1 : c0 ≤ c0 * (a + N + 2 + 1) := Nat.le_mul_of_pos_right c0 (by wr_omega)
    have h2 : (a + N + 2 + 2) ^ e_dyn ≤ (2 * M) ^ e_dyn := Nat.pow_le_pow_left (by wr_omega) e_dyn
    exact h1.trans (hc0_b.trans h2)
  have hda_le : dynAmortizedCost c0 (a + N + 1) ≤ (2 * M) ^ e_dyn :=
    (dynAmortizedCost_mono (by wr_omega : a + N + 1 ≤ a + N + 2)).trans
      (hda_b.trans (Nat.pow_le_pow_left (by wr_omega) e_dyn))
  have h2M_pow : (2 * M) ^ e_dyn ≤ M ^ (2 * e_dyn) := by
    have h2le : 2 * M ≤ M ^ 2 := by wr_nlinarith
    calc (2 * M) ^ e_dyn ≤ (M ^ 2) ^ e_dyn := Nat.pow_le_pow_left h2le e_dyn
      _ = M ^ (2 * e_dyn) := (pow_mul M 2 e_dyn).symm
  have hc0_M : c0 ≤ M ^ (2 * e_dyn) := hc0_le.trans h2M_pow
  have hda_M : dynAmortizedCost c0 (a + N + 1) ≤ M ^ (2 * e_dyn) := hda_le.trans h2M_pow
  have hcwt_M : cwt ≤ M ^ e_wt :=
    (Nat.le_mul_of_pos_right cwt (by wr_omega : 0 < N + 1)).trans hwt_b
  have hcbq_M : cbq ≤ M ^ e_bq :=
    (Nat.le_mul_of_pos_right cbq (by wr_omega : 0 < N + 1)).trans hbq_b
  have hlD_le : (folioApexFormula p a d).encode.length ≤ M := by
    have h1 : (folioApexDynCodeFn (encodeTriple p a d)).length ≤ folioApexDynListMinCap p a d := by
      unfold folioApexDynListMinCap minListCap; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : folioApexDynCodeFn (encodeTriple p a d) = (folioApexFormula p a d).encode := by
      unfold folioApexDynCodeFn; rw [decodeTriple_encodeTriple]
    rw [h2] at h1; wr_omega
  have hlB_le : (apexGridBagFormula p).encode.length ≤ M := by
    have h1 : (folioApexBagCodeFn p).length ≤ folioApexBagListMinCap p := by
      unfold folioApexBagListMinCap minListCap; exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans h1 (by wr_omega)
  have hM2_ge : 4000000 ≤ M ^ 2 := by
    rw [sq]; exact le_trans (by decide) (Nat.mul_le_mul hM2002 hM2002)
  have hM2_ge_2M : 2 * M ≤ M ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right M (by wr_omega)
  have hM2_ge_2002M : 2002 * M ≤ M ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right M hM2002
  have hdblCost_le : ∀ mcap, mcap ≤ M → evalCodeDoublingCost mcap ≤ M ^ 4 := fun mcap hm => by
    unfold evalCodeDoublingCost evalStepCost
    have hK : 2 * max 1 mcap ≤ 2 * M := by wr_omega
    have hsz : Nat.size (2 * max 1 mcap) ≤ 2 * M := (nat_size_le_self _).trans hK
    have h1 : 4 * (2 * max 1 mcap) ≤ 8 * M := by wr_omega
    have h2 : 110 * (Nat.size (2 * max 1 mcap) + 1) + 320 + 120 ≤ 300 * M := by wr_omega
    have hmul := Nat.mul_le_mul h1 h2
    have hM4 : 2400 * M ^ 2 + 400 ≤ M ^ 4 := by
      calc 2400 * M ^ 2 + 400 ≤ 2401 * M ^ 2 := by wr_omega
        _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = M ^ 4 := by ring
    have heq8 : 8 * M * (300 * M) = 2400 * M ^ 2 := by ring
    wr_linarith only [hmul, hM4, heq8]
  have hE := show folioApexBudgetExp e_dyn e_wt e_bq = 2 * e_dyn + e_wt + e_bq + 25 from rfl
  have hpow_mono : ∀ k, k ≤ folioApexBudgetExp e_dyn e_wt e_bq → M ^ k ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq :=
    fun k hk => Nat.pow_le_pow_right hM_pos hk
  -- 1. `folioApexWidthBound ≤ M ^ dSpace`
  have hwB_pow : folioApexWidthBound (p, a, d) ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq :=
    (show folioApexWidthBound (p, a, d) ≤ M ^ 1 by simp; wr_omega).trans (hpow_mono 1 (by wr_omega))
  -- 2. `folioApexBoundTime ≤ M ^ dSpace`
  have hbT_pow : folioApexBoundTime (p, a, d) ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq := by
    have hcW_le : (codeArr folioApexWidthCode).length ≤ folioApexMinBase := by
      have := folioApexMinBase_bounds.2.1; wr_omega
    have h1 : folioApexBoundTime (p, a, d) ≤ M ^ 5 := by
      unfold folioApexBoundTime evalCodeDoublingSpace; dsimp only
      have hct := hdblCost_le (folioApexWidthMinCap p a d) (by wr_omega)
      have hM5 : 30 * M + M ^ 4 + 600 ≤ M ^ 5 := by
        have hM2_le_4 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by wr_omega)
        calc 30 * M + M ^ 4 + 600 ≤ 2 * M ^ 4 := by wr_linarith only [hM2_ge, hM2_ge_2002M, hM2_le_4]
          _ ≤ M * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
          _ = M ^ 5 := by ring
      have hmx : max 1 (folioApexWidthMinCap p a d) ≤ M := max_le hM_pos (by wr_omega)
      wr_linarith only [hmb, hpN, haN, hdN, hpadN, hcW_le, hmx, hct, hM5, hM_def]
    exact h1.trans (hpow_mono 5 (by wr_omega))
  -- 3. `folioApexBudget ≤ M ^ dSpace`
  have hov_le : folioApexParamOverhead (p, a, d) ≤ M ^ 7 := by
    unfold folioApexParamOverhead emitCodeListDoublingSpace emitCodeListDoublingCost evalCodeDoublingSpace
    dsimp only
    have hctW := hdblCost_le (folioApexWidthMinCap p a d) (by wr_omega)
    have hctD := hdblCost_le (folioApexDynListMinCap p a d) (by wr_omega)
    have hctB := hdblCost_le (folioApexBagListMinCap p) (by wr_omega)
    have hD_mul : ((folioApexDynCodeFn (encodeTriple p a d)).length + 1) *
        (evalCodeDoublingCost (folioApexDynListMinCap p a d) + 120) ≤ (M + 1) * (M ^ 4 + 120) := by
      have hlD' : (folioApexDynCodeFn (encodeTriple p a d)).length ≤ M := by
        unfold folioApexDynCodeFn; rw [decodeTriple_encodeTriple]; exact hlD_le
      exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hB_mul : ((folioApexBagCodeFn p).length + 1) *
        (evalCodeDoublingCost (folioApexBagListMinCap p) + 120) ≤ (M + 1) * (M ^ 4 + 120) := by
      have hlB' : (folioApexBagCodeFn p).length ≤ M := hlB_le
      exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hM7 : 60 * M + M ^ 4 + 2 * ((M + 1) * (M ^ 4 + 120)) + 6000 ≤ M ^ 7 := by
      have h1 : M + 1 ≤ 2 * M := by wr_omega
      have h2 : M ^ 4 + 120 ≤ 2 * M ^ 4 := by
        have : 120 ≤ M ^ 4 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
        wr_omega
      have h3 : (M + 1) * (M ^ 4 + 120) ≤ 4 * M ^ 5 := by
        calc (M + 1) * (M ^ 4 + 120) ≤ (2 * M) * (2 * M ^ 4) := Nat.mul_le_mul h1 h2
          _ = 4 * M ^ 5 := by ring
      have h4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have h5 : M ≤ M ^ 5 := Nat.le_self_pow (by wr_omega) M
      have h7 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM_pos (by wr_omega)
      calc 60 * M + M ^ 4 + 2 * ((M + 1) * (M ^ 4 + 120)) + 6000
          ≤ 100 * M ^ 5 := by wr_linarith only [h3, h4, h5, h7, hM2_ge]
        _ ≤ M ^ 2 * M ^ 5 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = M ^ 7 := by ring
    have hmxW : max 1 (folioApexWidthMinCap p a d) ≤ M := max_le hM_pos (by wr_omega)
    have hmxD : max 1 (folioApexDynListMinCap p a d) ≤ M := max_le hM_pos (by wr_omega)
    have hmxB : max 1 (folioApexBagListMinCap p) ≤ M := max_le hM_pos (by wr_omega)
    have hkBq_def : folioApexKBq (p, a, d) = kBq := rfl
    unfold folioApexDynListMinCap at hmxD hD_mul
    unfold folioApexBagListMinCap at hmxB hB_mul
    wr_linarith only [hmb, hpN, haN, hdN, hpadN, hwBN, hkBqN, hkBq_def, hmxW, hmxD, hmxB,
      hctW, hlD_le, hlB_le, hD_mul, hB_mul, hM7, hM_def]
  have hbud_pow : folioApexBudget c_dyn C_wt C_bq (p, a, d) N ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq := by
    unfold folioApexBudget folioApexMarkerExitSpace folioApexMarkerExitCost folioApexExtractQuotSpace witnessBound
    dsimp only
    have hss : a * a + a + 4 ≤ 2 * M ^ 2 := by
      have : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have : M ≤ M ^ 2 := Nat.le_self_pow (by wr_omega) M
      wr_omega
    have hssN : (a * a + a + 4) * N + 2 ≤ 3 * M ^ 3 := by
      have h1 : (a * a + a + 4) * N ≤ (2 * M ^ 2) * M := Nat.mul_le_mul hss (by wr_omega)
      have h2 : 2 ≤ M ^ 3 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
      have h3 : 2 * M ^ 2 * M = 2 * M ^ 3 := by ring
      wr_omega
    have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by wr_omega) M
    have hM3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM_pos (by wr_omega)
    have hdynS : dynAmortizedCost c0 (a + N + 1) + c0 + 150 ≤ 3 * M ^ (2 * e_dyn + 1) := by
      have h150 : 150 ≤ M ^ (2 * e_dyn + 1) := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
      have h1 : c0 ≤ M ^ (2 * e_dyn + 1) := hc0_M.trans (Nat.pow_le_pow_right hM_pos (by wr_omega))
      have h2 : dynAmortizedCost c0 (a + N + 1) ≤ M ^ (2 * e_dyn + 1) :=
        hda_M.trans (Nat.pow_le_pow_right hM_pos (by wr_omega))
      wr_omega
    have hsw : 4 * (c0 * ((a * a + a + 4) * N + 2) + (4 * (a * a + a + 4) * N + 8) *
        (dynAmortizedCost c0 (a + N + 1) + c0 + 150)) ≤ M ^ (2 * e_dyn + 8) := by
      have h1 : c0 * ((a * a + a + 4) * N + 2) ≤ M ^ (2 * e_dyn) * (3 * M ^ 3) :=
        Nat.mul_le_mul hc0_M hssN
      have h4ss : 4 * (a * a + a + 4) * N + 8 ≤ 12 * M ^ 3 := by
        have : 4 * (a * a + a + 4) * N = 4 * ((a * a + a + 4) * N) := by ring
        wr_linarith only [hssN, this]
      have h2 : (4 * (a * a + a + 4) * N + 8) * (dynAmortizedCost c0 (a + N + 1) + c0 + 150) ≤
          (12 * M ^ 3) * (3 * M ^ (2 * e_dyn + 1)) :=
        Nat.mul_le_mul h4ss hdynS
      have he1 : M ^ (2 * e_dyn) * (3 * M ^ 3) = 3 * M ^ (2 * e_dyn + 3) := by ring
      have he2 : (12 * M ^ 3) * (3 * M ^ (2 * e_dyn + 1)) = 36 * M ^ (2 * e_dyn + 4) := by ring
      have he3 : M ^ (2 * e_dyn + 3) ≤ M ^ (2 * e_dyn + 4) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have he4 : 156 * M ^ (2 * e_dyn + 4) ≤ M ^ (2 * e_dyn + 8) := by
        have h156 : 156 ≤ M ^ 4 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
        calc 156 * M ^ (2 * e_dyn + 4) ≤ M ^ 4 * M ^ (2 * e_dyn + 4) := Nat.mul_le_mul_right _ h156
          _ = M ^ (2 * e_dyn + 8) := by ring
      wr_linarith only [h1, h2, he1, he2, he3, he4]
    have hcompWt : cwt * ((a * a + a + 4) * N + 2) ≤ 3 * M ^ (e_wt + 3) := by
      calc cwt * ((a * a + a + 4) * N + 2) ≤ M ^ e_wt * (3 * M ^ 3) := Nat.mul_le_mul hcwt_M hssN
        _ = 3 * M ^ (e_wt + 3) := by ring
    have hglue : (a + 2) * (100 * (cwt * ((a * a + a + 4) * N + 2)) + 500 * (N + a + 2)) ≤
        M ^ (e_wt + 7) := by
      have ha2 : a + 2 ≤ 2 * M := by wr_omega
      have h500 : 500 * (N + a + 2) ≤ 1000 * M := by wr_omega
      have h1000 : 1000 * M ≤ 1000 * M ^ (e_wt + 3) :=
        Nat.mul_le_mul_left 1000 (Nat.le_self_pow (Nat.succ_ne_zero _) M)
      have h1 : (a + 2) * (100 * (cwt * ((a * a + a + 4) * N + 2)) + 500 * (N + a + 2)) ≤
          (2 * M) * (1300 * M ^ (e_wt + 3)) := Nat.mul_le_mul ha2 (by wr_linarith only [hcompWt, h500, h1000])
      have he1 : (2 * M) * (1300 * M ^ (e_wt + 3)) = 2600 * M ^ (e_wt + 4) := by ring
      have he2 : 2600 * M ^ (e_wt + 4) ≤ M ^ (e_wt + 7) := by
        have h2600 : 2600 ≤ M ^ 3 := le_trans (by wr_omega) (Nat.pow_le_pow_right hM_pos (by wr_omega : 2 ≤ 3))
        calc 2600 * M ^ (e_wt + 4) ≤ M ^ 3 * M ^ (e_wt + 4) := Nat.mul_le_mul_right _ h2600
          _ = M ^ (e_wt + 7) := by ring
      wr_linarith only [h1, he1, he2]
    have hwtM : cwt * (2 * (a + N) + (a * a + N) + 2) ≤ 3 * M ^ (e_wt + 2) := by
      have h1 : 2 * (a + N) + (a * a + N) + 2 ≤ 3 * M ^ 2 := by
        have : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
        wr_omega
      calc cwt * (2 * (a + N) + (a * a + N) + 2) ≤ M ^ e_wt * (3 * M ^ 2) := Nat.mul_le_mul hcwt_M h1
        _ = 3 * M ^ (e_wt + 2) := by ring
    have hbqM : cbq * (2 * (a + N) + (a * a + N) + cwt * (2 * (a + N) + (a * a + N) + 2) + 2) ≤
        6 * M ^ (e_wt + e_bq + 2) := by
      have h1 : 2 * (a + N) + (a * a + N) + 2 ≤ 3 * M ^ (e_wt + 2) := by
        have : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
        have : 3 * M ^ 2 ≤ 3 * M ^ (e_wt + 2) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hM_pos (by wr_omega))
        wr_omega
      calc cbq * (2 * (a + N) + (a * a + N) + cwt * (2 * (a + N) + (a * a + N) + 2) + 2)
          ≤ M ^ e_bq * (6 * M ^ (e_wt + 2)) := Nat.mul_le_mul hcbq_M (by wr_omega)
        _ = 6 * M ^ (e_wt + e_bq + 2) := by ring
    have hmark :
        (5 + (6 + 5 * (a + N) + 2 * (a * a + N)) + cwt * (2 * (a + N) + (a * a + N) + 2) +
          (4 + 3 * (cwt * (2 * (a + N) + (a * a + N) + 2))) + (a * a + N + (a + N)) +
          ((p * p + 1) + 1 + (p * p + 1) * (a + N + 1) + 0 + 1) +
          (1 + cbq * (2 * (a + N) + (a * a + N) + cwt * (2 * (a + N) + (a * a + N) + 2) + 2)) +
          (p * p + 1 + 1) + (a + N + 1) + (a + N) + N + (2 * (a + N) + 4 * p * p + 6)) +
        (35 * N + 220 * N + 850 * (a + N) + 250 * (a * a + N) +
          125 * (cwt * (2 * (a + N) + (a * a + N) + 2)) +
          (1 + cbq * (2 * (a + N) + (a * a + N) + cwt * (2 * (a + N) + (a * a + N) + 2) + 2)) +
          550 * p * p + 2500) ≤
        M ^ (e_wt + e_bq + 7) := by
      have haa : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have hpp : p * p ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have h4pp : 4 * p * p = 4 * (p * p) := Nat.mul_assoc ..
      have h550pp : 550 * p * p = 550 * (p * p) := Nat.mul_assoc ..
      have hwit : (p * p + 1) * (a + N + 1) ≤ (2 * M ^ 2) * (2 * M) :=
        Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have hwit2 : (2 * M ^ 2) * (2 * M) = 4 * M ^ 3 := by ring
      have hM3_b : M ^ 3 ≤ M ^ (e_wt + e_bq + 3) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have hM2_b : M ^ (e_wt + 2) ≤ M ^ (e_wt + e_bq + 3) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have hMbq_b : M ^ (e_wt + e_bq + 2) ≤ M ^ (e_wt + e_bq + 3) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have hfin : 4000 * M ^ (e_wt + e_bq + 3) ≤ M ^ (e_wt + e_bq + 7) := by
        have h4000 : 4000 ≤ M ^ 4 := le_trans (by wr_omega) (Nat.pow_le_pow_right hM_pos (by wr_omega : 2 ≤ 4))
        calc 4000 * M ^ (e_wt + e_bq + 3) ≤ M ^ 4 * M ^ (e_wt + e_bq + 3) := Nat.mul_le_mul_right _ h4000
          _ = M ^ (e_wt + e_bq + 7) := by ring
      rw [h4pp, h550pp]
      have h1M3 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM_pos
      wr_linarith only [haa, hpp, hwit, hwit2, hM2, hM3, hM3_b, hM2_b, hMbq_b, hwtM, hbqM, hfin, haN, hpN, hM_def, hM2_ge, h1M3]
    have hlin : 4000 * ((a * a + a + 4) * N + a * a + p * p + 2) + 200 * (cwt * ((a * a + a + 4) * N + 2)) + 20000 ≤
        M ^ (e_wt + 7) := by
      have haa : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have hpp : p * p ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have h1 : 4000 * ((a * a + a + 4) * N + a * a + p * p + 2) + 20000 ≤ 40000 * M ^ 3 := by
        wr_linarith only [hssN, haa, hpp, hM2, hM3, hM2_ge]
      have h2 : M ^ 3 ≤ M ^ (e_wt + 3) := Nat.pow_le_pow_right hM_pos (Nat.le_add_left 3 e_wt)
      have h3 : 41000 * M ^ (e_wt + 3) ≤ M ^ (e_wt + 7) := by
        have h41 : 41000 ≤ M ^ 4 := le_trans (by wr_linarith only [hM2_ge]) (Nat.pow_le_pow_right hM_pos (by decide : 2 ≤ 4))
        calc 41000 * M ^ (e_wt + 3) ≤ M ^ 4 * M ^ (e_wt + 3) := Nat.mul_le_mul_right _ h41
          _ = M ^ (e_wt + 7) := by ring
      wr_linarith only [h1, h2, h3, hcompWt, Nat.zero_le (M ^ (e_wt + 3))]
    -- Sum all 5 terms ≤ `5 * M ^ (2 * e_dyn + e_wt + e_bq + 8) ≤ M ^ (2 * e_dyn + e_wt + e_bq + 25)`
    have hT : 2 * e_dyn + e_wt + e_bq + 8 ≤ folioApexBudgetExp e_dyn e_wt e_bq := by wr_omega
    have h1 : M ^ 7 ≤ M ^ (2 * e_dyn + e_wt + e_bq + 8) := Nat.pow_le_pow_right hM_pos (by wr_omega)
    have h2 : M ^ (2 * e_dyn + 8) ≤ M ^ (2 * e_dyn + e_wt + e_bq + 8) := Nat.pow_le_pow_right hM_pos (by wr_omega)
    have h3 : M ^ (e_wt + 7) ≤ M ^ (2 * e_dyn + e_wt + e_bq + 8) := Nat.pow_le_pow_right hM_pos (by wr_omega)
    have h4 : M ^ (e_wt + e_bq + 7) ≤ M ^ (2 * e_dyn + e_wt + e_bq + 8) := Nat.pow_le_pow_right hM_pos (by wr_omega)
    have h5 : 5 * M ^ (2 * e_dyn + e_wt + e_bq + 8) ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq := by
      have h5le : 5 ≤ M ^ 17 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
      calc 5 * M ^ (2 * e_dyn + e_wt + e_bq + 8)
          ≤ M ^ 17 * M ^ (2 * e_dyn + e_wt + e_bq + 8) := Nat.mul_le_mul_right _ h5le
        _ = M ^ folioApexBudgetExp e_dyn e_wt e_bq := by rw [hE, ← pow_add]; congr 1; wr_omega
    wr_linarith only [hov_le, hsw, hglue, hmark, hlin, h1, h2, h3, h4, h5]
  exact ⟨hbud_pow, hwB_pow, hbT_pow⟩

/-! ## Section 3: Verified width-bound evaluator (`folioApexBoundEntry`) -/

/-- Runtime width-bound evaluator for the apex-or-folio step of Lemma 14.1: given `[p, a, d, hp]`,
evaluates `kDyn := folioApexWidth p a d` via `folioApexParamEmitMod`, writes `3 * kDyn + a + 2` at
`hp`, and returns the bump-allocator end pointer. -/
wram_def folioApexBoundEntry (pPair pLoadW pEvalDbl : ℕ) (p, a, d, hp) {
  ad := pPair(a, d)
  pad := pPair(p, ad)
  progW := hp + 1
  lenW := pLoadW(progW)
  resHp := progW + lenW
  endPtr := pEvalDbl(progW, pad, resHp)
  kDyn := mem[resHp]
  mem[hp] := 3 * kDyn + a + 2
  return endPtr
}

private lemma free_le_block_f (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate ..)

private lemma block_merge_le_f {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h := Assn.block_add a (b - a) (c - b)
  rw [Nat.add_sub_of_le h1, show (b - a) + (c - b) = c - a by wr_omega] at h
  exact h.symm

private lemma pt_le_block1_f (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  rw [← Assn.list_singleton]; exact Assn.list_le_block rfl

theorem folioApexBoundEntry_meets {w : ℕ} {prog : Program} {f pPair pLoadW pEvalDbl : ℕ}
    (hp : prog.procs[f]? = some (folioApexBoundEntry pPair pLoadW pEvalDbl))
    (hPair : Meets w prog pPair (wramPairSpec w))
    (hLoadW : Meets w prog pLoadW (writeConstListSpec w (codeArr folioApexWidthCode)))
    (hEvalDbl : Meets w prog pEvalDbl (evalCodeDoublingSpec w folioApexWidthCode folioApexWidthCode_eval)) :
    Meets w prog f (folioApexBoundSpec w folioApexWidthBound folioApexBoundTime) := by
  sep_enter ⟨p, a, d, r⟩ with hbW hfit
  have hmb := folioApexMinBase_bounds
  wr_set cW := codeArr folioApexWidthCode
  wr_set pad := encodeTriple p a d
  wr_set mW := folioApexWidthMinCap p a d
  wr_set spW := evalCodeDoublingSpace mW
  wr_set T := folioApexBoundTime (p, a, d)
  have hT_def : T = folioApexMinBase + p + a + d + pad + spW + evalCodeDoublingCost mW + 10 * cW.length + 500 := rfl
  have hw10 : 10 < 2 ^ w := by wr_omega
  have hpairAD_le : Nat.pair a d ≤ pad := by
    have h1 : Nat.pair a d ≤ Nat.pair p (Nat.pair a d) := Nat.right_le_pair p (Nat.pair a d)
    exact h1
  have hpad_w : Nat.pair p (Nat.pair a d) < 2 ^ w := by change pad < 2 ^ w; wr_omega
  have hcW_w : ∀ v ∈ cW, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.1 v hv) (by wr_omega)
  have h3k_w : 3 * folioApexWidth p a d + a + 2 < 2 ^ w := by simpa [folioApexWidthBound] using hbW
  have hspW_eq : evalCodeDoublingSpace (minCodeCap folioApexWidthCode folioApexWidthCode_eval pad) = spW := rfl
  have hfn_eq : folioApexWidthFn pad = folioApexWidth p a d := by
    simp [folioApexWidthFn, pad, decodeTriple_encodeTriple]
  -- Split free memory `[hp, hp + T + r)` into `1`, `cW.length`, `spW + (r + (T - (1 + cW.length + spW)))`
  have hrem_split : T + r = 1 + (cW.length + (spW + (r + (T - (1 + cW.length + spW))))) := by wr_omega
  rw [hrem_split]
  sep_apply Assn.free_add' hp_1 1 (cW.length + (spW + (r + (T - (1 + cW.length + spW)))))
  sep_apply Assn.free_add' (hp_1 + 1) cW.length (spW + (r + (T - (1 + cW.length + spW))))
  sep_step from (a, d)
  sep_step from (p, Nat.pair a d)
  -- match returned pair to encoded triple
  have hpad_eq : pad_1 = pad := by assumption
  sep_step -- progW := hp + 1
  sep_step from (hp_1 + 1)
  sep_step -- resHp := progW + lenW
  have hres_free :
      Assn.free (hp_1 + 1 + cW.length) (spW + (r + (T - (1 + cW.length + spW)))) =
      Assn.free (hp_1 + 1 + cW.length)
        (evalCodeDoublingSpace (minCodeCap folioApexWidthCode folioApexWidthCode_eval pad) +
          (r + (T - (1 + cW.length + spW)))) := rfl
  have hres_w : resHp + evalCodeDoublingSpace (minCodeCap folioApexWidthCode folioApexWidthCode_eval pad) +
      (r + (T - (1 + cW.length + spW))) < 2 ^ w := by rw [hspW_eq]; wr_omega
  sep_apply hres_free
  sep_step from (pad, r + (T - (1 + cW.length + spW)))
  have hend_le : endPtr ≤ hp_1 + folioApexBoundTime (p, a, d) := by
    change endPtr ≤ hp_1 + T; rw [hspW_eq] at *; wr_omega
  sep_step -- kDyn := mem[resHp]
  rw [hfn_eq]
  sep_step -- mem[hp] := 3 * kDyn + a + 2
  sep_apply Assn.free_add' endPtr r (T - (1 + cW.length + spW))
  have hpt_hp : Assn.list hp_1 ((List.replicate 1 0).set 0 (3 * folioApexWidth p a d + a + 2)) =
      (hp_1 ↦ folioApexWidthBound (p, a, d)) := by simp [Assn.list, folioApexWidthBound]
  rw [hpt_hp]
  sep_run
  sep_apply Assn.list_le_block (a := hp_1 + 1) (l := cW) (n := cW.length) rfl
  sep_apply pt_le_block1_f (hp_1 + 1 + cW.length) (folioApexWidth p a d)
  sep_apply (show Assn.block (hp_1 + 1) cW.length * Assn.block (hp_1 + 1 + cW.length) 1 =
      Assn.block (hp_1 + 1) (cW.length + 1) from (Assn.block_add ..).symm)
  sep_apply (show Assn.block (hp_1 + 1) (cW.length + 1) *
      Assn.block (hp_1 + 1 + cW.length + 1) (endPtr - (hp_1 + 1 + cW.length + 1)) =
      Assn.block (hp_1 + 1) (endPtr - (hp_1 + 1)) by
    rw [show hp_1 + 1 + cW.length + 1 = hp_1 + 1 + (cW.length + 1) by wr_omega, ← Assn.block_add]
    congr 1; wr_omega)
  sep_entail
  have hmW_eq : minCodeCap folioApexWidthCode folioApexWidthCode_eval pad = mW := rfl
  rw [hmW_eq]
  wr_omega

/-! ## Section 4: Verified 3-parameter threshold tester (`folioApexFitsEntry`) and
`folioApexFitsMod` -/

/-- Exact capped-evaluation threshold tester for the apex-or-folio step of Lemma 14.1
(`thresholdFitsSpec3`): tests `folioApexThreshold θ_dyn θ_wt θ_bq (p, a, d) ≤ N` in polynomial space
`fitsSpace3 dFits p a d N` and `AlmostLinear` time `folioApexFitsCost T_dyn T_wt T_bq (p, a, d) N`.
-/
wram_def folioApexFitsEntry
    (pPairCap pLoadW pLoadDL pLoadDW pLoadBL pLoadBW pEvalCap pEmitCap pDynFits pWtFits pBqFits minBase : ℕ)
    (p, a, d, N, hp) {
  if N < minBase {
    mem[hp] := 0
    return hp + 1
  }
  if N < p {
    mem[hp] := 0
    return hp + 1
  }
  if N < a {
    mem[hp] := 0
    return hp + 1
  }
  if N < d {
    mem[hp] := 0
    return hp + 1
  }
  enc1 := pPairCap(a, d, N)
  if enc1 == 0 {
    mem[hp] := 0
    return hp + 1
  }
  ad := enc1 - 1
  enc2 := pPairCap(p, ad, N)
  if enc2 == 0 {
    mem[hp] := 0
    return hp + 1
  }
  pad := enc2 - 1
  progW := hp + 1
  lenW := pLoadW(progW)
  buf := progW + lenW
  bufEnd := buf + (3 + 5 * N)
  resW := pEvalCap(progW, pad, N, buf)
  if resW == 0 {
    mem[hp] := 0
    return bufEnd
  }
  kDyn := resW - 1
  kBq := 3 * (kDyn + 1)
  bW := 3 * kDyn + a + 2
  if N < kBq {
    mem[hp] := 0
    return bufEnd
  }
  if N < bW {
    mem[hp] := 0
    return bufEnd
  }
  progDL := bufEnd
  lenDL := pLoadDL(progDL)
  progDW := progDL + lenDL
  lenDW := pLoadDW(progDW)
  dynBuf := progDW + lenDW
  dynEnd := dynBuf + N
  resDyn := pEmitCap(progDL, progDW, pad, N, dynBuf, buf)
  if resDyn == 0 {
    mem[hp] := 0
    return dynEnd
  }
  dynLen := resDyn - 1
  progBL := dynEnd
  lenBL := pLoadBL(progBL)
  progBW := progBL + lenBL
  lenBW := pLoadBW(progBW)
  bagBuf := progBW + lenBW
  bagEnd := bagBuf + N
  resBag := pEmitCap(progBL, progBW, p, N, bagBuf, buf)
  if resBag == 0 {
    mem[hp] := 0
    return bagEnd
  }
  bagLen := resBag - 1
  end1 := pDynFits(kDyn, a + 1, dynBuf, dynLen, N + 2, bagEnd)
  ok1 := mem[bagEnd]
  if ok1 == 0 {
    mem[hp] := 0
    return end1
  }
  end2 := pWtFits(kDyn, N, end1)
  ok2 := mem[end1]
  if ok2 == 0 {
    mem[hp] := 0
    return end2
  }
  end3 := pBqFits(kBq, bagBuf, bagLen, N, end2)
  ok3 := mem[end2]
  mem[hp] := ok3
  return end3
}

private lemma folioApexMinBase_lt_fitsSpace3 (d_dyn d_wt d_bq p a d N : ℕ) :
    folioApexMinBase < fitsSpace3 (folioApexFitsDegree d_dyn d_wt d_bq) p a d N := by
  unfold fitsSpace3 folioApexFitsDegree
  have h1 : 2 ^ (Nat.log2 folioApexMinBase + 1) ≤ (p + a + d + N + 2) ^ (2 * max d_dyn (max d_wt d_bq) + max 15 (Nat.log2 folioApexMinBase + 2) + 1) := by
    calc 2 ^ (Nat.log2 folioApexMinBase + 1)
        ≤ (p + a + d + N + 2) ^ (Nat.log2 folioApexMinBase + 1) := Nat.pow_le_pow_left (by wr_omega) _
      _ ≤ (p + a + d + N + 2) ^ (2 * max d_dyn (max d_wt d_bq) + max 15 (Nat.log2 folioApexMinBase + 2) + 1) :=
          Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2 : folioApexMinBase < 2 ^ (Nat.log2 folioApexMinBase + 1) := Nat.lt_log2_self
  wr_omega

private lemma evalCodeCapped_match_iff (c : Nat.Partrec.Code) {fn : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (fn x)) (x cap : ℕ) :
    (match runMachine (codeArr c) cap x with | some y => y + 1 | none => 0) =
      if minCodeCap c hc x ≤ cap then fn x + 1 else 0 := by
  by_cases h : minCodeCap c hc x ≤ cap
  · rw [ite_eq_left h, (runMachine_eq_some_iff c hc cap x).mpr h]
  · rw [ite_eq_right h]
    cases hrm : runMachine (codeArr c) cap x with
    | none => rfl
    | some y =>
      have hle : minCodeCap c hc x ≤ cap := by
        have h1 := runMachine_sound hc hrm
        subst h1
        exact (runMachine_eq_some_iff c hc cap x).mp hrm
      exact absurd hle h

set_option maxHeartbeats 6000000 in
theorem folioApexFitsEntry_meets {w d_dyn d_wt d_bq : ℕ}
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    {prog : Program}
    {f pPairCap pLoadW pLoadDL pLoadDW pLoadBL pLoadBW pEvalCap pEmitCap pDynFits pWtFits pBqFits : ℕ}
    (hp : prog.procs[f]? = some (folioApexFitsEntry
      pPairCap pLoadW pLoadDL pLoadDW pLoadBL pLoadBW pEvalCap pEmitCap pDynFits pWtFits pBqFits folioApexMinBase))
    (hPairCap : Meets w prog pPairCap (wramPairCappedSpec w))
    (hLoadW : Meets w prog pLoadW (writeConstListSpec w (codeArr folioApexWidthCode)))
    (hLoadDL : Meets w prog pLoadDL (writeConstListSpec w (codeArr folioApexDynLenCode)))
    (hLoadDW : Meets w prog pLoadDW (writeConstListSpec w (codeArr folioApexDynWordCode)))
    (hLoadBL : Meets w prog pLoadBL (writeConstListSpec w (codeArr folioApexBagLenCode)))
    (hLoadBW : Meets w prog pLoadBW (writeConstListSpec w (codeArr folioApexBagWordCode)))
    (hEvalCap : Meets w prog pEvalCap (evalCodeCappedSpec w))
    (hEmitDyn : Meets w prog pEmitCap
      (emitCodeListCappedSpec w folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval))
    (hEmitBag : Meets w prog pEmitCap
      (emitCodeListCappedSpec w folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval))
    (hDynFits : Meets w prog pDynFits (dynFitsSpec w θ_dyn d_dyn T_dyn))
    (hWtFits : Meets w prog pWtFits (thresholdFitsSpec w θ_wt d_wt T_wt))
    (hBqFits : Meets w prog pBqFits (bagQueryFitsSpec w θ_bq d_bq T_bq)) :
    Meets w prog f (thresholdFitsSpec3 w (folioApexThreshold θ_dyn θ_wt θ_bq)
      (folioApexFitsDegree d_dyn d_wt d_bq) (folioApexFitsCost T_dyn T_wt T_bq)) := by
  sep_enter ⟨p, a, d, N, r⟩ with hFit
  wr_set dFits := folioApexFitsDegree d_dyn d_wt d_bq
  wr_set big := fitsSpace3 dFits p a d N
  wr_set M := p + a + d + N + 2
  wr_set θ := folioApexThreshold θ_dyn θ_wt θ_bq
  wr_set Tf := folioApexFitsCost T_dyn T_wt T_bq
  have hmb := folioApexMinBase_bounds
  have hmb_lt : folioApexMinBase < big := folioApexMinBase_lt_fitsSpace3 d_dyn d_wt d_bq p a d N
  have hM_le_big : M ^ 16 ≤ big := by
    unfold big fitsSpace3 dFits folioApexFitsDegree
    exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM_le : M ≤ big := le_trans (Nat.le_self_pow (by wr_omega) M) hM_le_big
  have h1_le : 1 ≤ big := by wr_omega
  have hTf_ge : 2000 ≤ Tf (p, a, d) N := by unfold Tf folioApexFitsCost; dsimp only; wr_omega
  have hfree0 : big + r = 1 + (r + (big - 1)) := by wr_omega
  have hfail : ∀ (hnot : ¬ θ (p, a, d) ≤ N), (if θ (p, a, d) ≤ N then (1 : ℕ) else 0) = 0 :=
    fun hnot => ite_eq_right hnot
  -- Check 1: `if N < folioApexMinBase`
  sep_step
  · have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
    rw [hfree0]; sep_apply Assn.free_add' hp_1 1 (r + (big - 1)); sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
    sep_step; sep_step; sep_run
    rw [hfail hnot]
    simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
      Nat.sub_self, Assn.block_zero, mul_one]
    sep_entail
  · sep_step -- skip
    sep_step -- Check 2: `if N < p`
    · have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
      rw [hfree0]; sep_apply Assn.free_add' hp_1 1 (r + (big - 1)); sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
      sep_step; sep_step; sep_run
      rw [hfail hnot]
      simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
        Nat.sub_self, Assn.block_zero, mul_one]
      sep_entail
    · sep_step -- skip
      sep_step -- Check 3: `if N < a`
      · have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
        rw [hfree0]; sep_apply Assn.free_add' hp_1 1 (r + (big - 1)); sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
        sep_step; sep_step; sep_run
        rw [hfail hnot]
        simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
          Nat.sub_self, Assn.block_zero, mul_one]
        sep_entail
      · sep_step -- skip
        sep_step -- Check 4: `if N < d`
        · have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
          rw [hfree0]; sep_apply Assn.free_add' hp_1 1 (r + (big - 1)); sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
          sep_step; sep_step; sep_run
          rw [hfail hnot]
          simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
            Nat.sub_self, Assn.block_zero, mul_one]
          sep_entail
        · sep_step -- skip
          -- Now `folioApexMinBase ≤ N`, `p ≤ N`, `a ≤ N`, `d ≤ N`!
          have h2000 : 2000 ≤ N := by wr_omega
          sep_step from (a, d, N) -- enc1 := pPairCap(a, d, N)
          subst henc1
          sep_step -- if enc1 == 0
          · have hnot_ad : ¬ Nat.pair a d ≤ N := by
              by_contra hle; rw [ite_eq_left hle] at hcond_4; wr_omega
            have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
            rw [hfree0]; sep_apply Assn.free_add' hp_1 1 (r + (big - 1)); sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
            sep_step; sep_step; sep_run
            rw [hfail hnot]
            simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
              Nat.sub_self, Assn.block_zero, mul_one]
            sep_entail
          · sep_step -- skip
            have hpairAD : Nat.pair a d ≤ N := by
              by_contra hgt; rw [ite_eq_right hgt] at hcond_4; wr_omega
            have henc1_val : (if Nat.pair a d ≤ N then Nat.pair a d + 1 else 0) = Nat.pair a d + 1 :=
              ite_eq_left hpairAD
            sep_step -- ad := enc1 - 1
            rw [henc1_val, Nat.add_sub_cancel] at had; subst had
            sep_step from (p, Nat.pair a d, N) -- enc2 := pPairCap(p, ad, N)
            subst henc2
            sep_step -- if enc2 == 0
            · have hnot_pad : ¬ encodeTriple p a d ≤ N := by
                unfold encodeTriple; by_contra hle; rw [ite_eq_left hle] at hcond_5; wr_omega
              have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
              rw [hfree0]; sep_apply Assn.free_add' hp_1 1 (r + (big - 1)); sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
              sep_step; sep_step; sep_run
              rw [hfail hnot]
              simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
                Nat.sub_self, Assn.block_zero, mul_one]
              sep_entail
            · sep_step -- skip
              have hpad_le : encodeTriple p a d ≤ N := by
                unfold encodeTriple; by_contra hgt; rw [ite_eq_right hgt] at hcond_5; wr_omega
              have henc2_val : (if Nat.pair p (Nat.pair a d) ≤ N then Nat.pair p (Nat.pair a d) + 1 else 0) =
                  encodeTriple p a d + 1 := ite_eq_left hpad_le
              sep_step -- pad := enc2 - 1
              rw [henc2_val, Nat.add_sub_cancel] at hpad; subst hpad
              wr_set cW := codeArr folioApexWidthCode
              wr_set cDL := codeArr folioApexDynLenCode
              wr_set cDW := codeArr folioApexDynWordCode
              wr_set cBL := codeArr folioApexBagLenCode
              wr_set cBW := codeArr folioApexBagWordCode
              have hcW_w : ∀ v ∈ cW, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.1 v hv) (by wr_omega)
              have hcDL_w : ∀ v ∈ cDL, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.2.1 v hv) (by wr_omega)
              have hcDW_w : ∀ v ∈ cDW, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.2.2.1 v hv) (by wr_omega)
              have hcBL_w : ∀ v ∈ cBL, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.2.2.2.1 v hv) (by wr_omega)
              have hcBW_w : ∀ v ∈ cBW, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.2.2.2.2 v hv) (by wr_omega)
              have hsp_pre : 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length + N +
                  cBL.length + cBW.length + N ≤ 10 * N := by wr_omega
              have hsp_sub :
                  dynFitsSpace d_dyn N (a + 1) N (N + 2) +
                  fitsSpace d_wt N N +
                  fitsSpace2 d_bq N N N ≤ big - 10 * N := by
                wr_set maxD := max d_dyn (max d_wt d_bq)
                have hM4 : 4 * N + 6 ≤ 4 * M := by wr_omega
                have hd1 : dynFitsSpace d_dyn N (a + 1) N (N + 2) ≤ (4 * M) ^ (maxD + 1) := by
                  unfold dynFitsSpace
                  calc (N + (a + 1) + N + (N + 2) + 2) ^ (d_dyn + 1)
                      ≤ (4 * M) ^ (d_dyn + 1) := Nat.pow_le_pow_left (by wr_omega) _
                    _ ≤ (4 * M) ^ (maxD + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
                have hd2 : fitsSpace d_wt N N ≤ (4 * M) ^ (maxD + 1) := by
                  unfold fitsSpace
                  calc (N + N + 2) ^ (d_wt + 1)
                      ≤ (4 * M) ^ (d_wt + 1) := Nat.pow_le_pow_left (by wr_omega) _
                    _ ≤ (4 * M) ^ (maxD + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
                have hd3 : fitsSpace2 d_bq N N N ≤ (4 * M) ^ (maxD + 1) := by
                  unfold fitsSpace2
                  calc (N + N + N + 2) ^ (d_bq + 1)
                      ≤ (4 * M) ^ (d_bq + 1) := Nat.pow_le_pow_left (by wr_omega) _
                    _ ≤ (4 * M) ^ (maxD + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
                have h4M : (4 * M) ^ (maxD + 1) ≤ M ^ (2 * maxD + 2) := by
                  have hle : 4 * M ≤ M ^ 2 := by wr_nlinarith
                  calc (4 * M) ^ (maxD + 1) ≤ (M ^ 2) ^ (maxD + 1) := Nat.pow_le_pow_left hle _
                    _ = M ^ (2 * maxD + 2) := by rw [← pow_mul, Nat.mul_add]
                have hbig_ge : M ^ (2 * maxD + 16) ≤ big := by
                  unfold big fitsSpace3 dFits folioApexFitsDegree
                  exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
                have h10N : 10 * N ≤ M ^ (2 * maxD + 2) := by
                  have : 10 * N ≤ M ^ 2 := by wr_nlinarith
                  exact this.trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
                have hfin : 4 * M ^ (2 * maxD + 2) ≤ M ^ (2 * maxD + 16) := by
                  have : M ^ (2 * maxD + 16) = M ^ 14 * M ^ (2 * maxD + 2) := by rw [← pow_add]; congr 1; wr_omega
                  have : 4 ≤ M ^ 14 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
                  wr_nlinarith
                wr_omega
              have h10N_le_big : 10 * N ≤ big := by
                have h1 : 10 * N ≤ M ^ 2 := by
                  rw [sq]
                  exact le_trans (Nat.mul_le_mul_right N (by dsimp [M]; wr_omega : 10 ≤ M))
                    (Nat.mul_le_mul_left M (by dsimp [M]; wr_omega : N ≤ M))
                have h2 : M ^ 2 ≤ M ^ 16 := Nat.pow_le_pow_right (by dsimp [M]; wr_omega) (by decide)
                wr_omega
              -- Split `hp_1` into `1`, `cW.length`, `3 + 5 * N`, and rest `big - (1 + cW.length + (3 + 5 * N)) + r`
              wr_set s1 := 1 + cW.length + (3 + 5 * N)
              rw [show big + r = 1 + (cW.length + ((3 + 5 * N) + ((big - s1) + r))) by wr_omega]
              sep_apply Assn.free_add' hp_1 1 (cW.length + ((3 + 5 * N) + ((big - s1) + r)))
              sep_apply Assn.free_add' (hp_1 + 1) cW.length ((3 + 5 * N) + ((big - s1) + r))
              sep_apply Assn.free_add' (hp_1 + 1 + cW.length) (3 + 5 * N) ((big - s1) + r)
              sep_step -- progW := hp + 1
              sep_step from (hp_1 + 1) -- lenW := pLoadW(progW)
              sep_step; sep_step -- buf, bufEnd
              subst hbuf hbufEnd
              sep_apply free_le_block_f (hp_1 + 1 + cW.length) (3 + 5 * N)
              have hvalW : CodeProgValid cW := codeArr_valid folioApexWidthCode
              sep_step from (cW, encodeTriple p a d, N) -- resW := pEvalCap(progW, pad, N, buf)
              have hresW_eq : (match runMachine cW N (encodeTriple p a d) with | some y => y + 1 | none => 0) =
                  if folioApexWidthMinCap p a d ≤ N then folioApexWidth p a d + 1 else 0 := by
                have h1 := evalCodeCapped_match_iff folioApexWidthCode folioApexWidthCode_eval (encodeTriple p a d) N
                have hfn : folioApexWidthFn (encodeTriple p a d) = folioApexWidth p a d := by
                  unfold folioApexWidthFn; rw [decodeTriple_encodeTriple]
                rw [hfn] at h1
                exact h1
              replace hresW : resW = if folioApexWidthMinCap p a d ≤ N then folioApexWidth p a d + 1 else 0 :=
                hresW.trans hresW_eq
              have hfold_s1 :
                  Assn.list (hp_1 + 1) cW * Assn.block (hp_1 + 1 + cW.length) (3 + 5 * N) ≤
                  Assn.block (hp_1 + 1) (hp_1 + 1 + cW.length + (3 + 5 * N) - (hp_1 + 1)) := by
                calc _ ≤ Assn.block (hp_1 + 1) cW.length * Assn.block (hp_1 + 1 + cW.length) (3 + 5 * N) :=
                      Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
                  _ = Assn.block (hp_1 + 1) (hp_1 + 1 + cW.length + (3 + 5 * N) - (hp_1 + 1)) := by
                      rw [← Assn.block_add]; congr 1; wr_omega
              -- Check 5: `if resW == 0`
              sep_step
              · have hnotW : ¬ folioApexWidthMinCap p a d ≤ N := by
                  by_contra hle; rw [ite_eq_left hle] at hresW; wr_omega
                have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
                rw [show (big - s1) + r = r + (big - s1) by wr_omega]
                sep_apply Assn.free_add' (hp_1 + 1 + cW.length + (3 + 5 * N)) r (big - s1)
                sep_step; sep_step; sep_run
                rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                sep_apply hfold_s1
                sep_entail
                unfold Tf folioApexFitsCost; dsimp only; wr_omega
              · sep_step -- skip
                have hmW_le : folioApexWidthMinCap p a d ≤ N := by
                  by_contra hgt; rw [ite_eq_right hgt] at hresW; wr_omega
                rw [ite_eq_left hmW_le] at hresW; subst hresW
                wr_set kDyn := folioApexWidth p a d
                wr_set kBq := widthTestBound kDyn
                sep_step -- kDyn := resW - 1
                have hkDyn_le : kDyn ≤ N := by
                  have hrm := (runMachine_eq_some_iff folioApexWidthCode folioApexWidthCode_eval N (encodeTriple p a d)).mpr hmW_le
                  have hfn : folioApexWidthFn (encodeTriple p a d) = kDyn := by
                    unfold folioApexWidthFn; rw [decodeTriple_encodeTriple]
                  rw [hfn] at hrm
                  unfold runMachine at hrm
                  wr_set fin := (stepMachine (codeArr folioApexWidthCode) N)^[N] (initMState (encodeTriple p a d))
                  have hinitB : MStateBounded ((codeArr folioApexWidthCode).length / 3) N (initMState (encodeTriple p a d)) := by
                    have hnd0 : 0 < (codeArr folioApexWidthCode).length / 3 := by
                      rw [codeArr_length]; have := codeSize_pos folioApexWidthCode; wr_omega
                    unfold MStateBounded initMState
                    exact ⟨by simp, by simp, by simp; wr_omega, fun f hf => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                      subst hf; exact ⟨hnd0, by simp, hpad_le, by simp, by simp⟩⟩
                  have hiterB : ∀ k, MStateBounded ((codeArr folioApexWidthCode).length / 3) N
                      ((stepMachine (codeArr folioApexWidthCode) N)^[k] (initMState (encodeTriple p a d))) := fun k => by
                    induction k with
                    | zero => exact hinitB
                    | succ k ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded (codeArr_valid folioApexWidthCode) ih
                  have hfinB := hiterB N
                  dsimp only at hrm
                  split_ifs at hrm with hm2
                  simp only [Option.some.injEq] at hrm
                  have : fin.2.1 ≤ N := hfinB.2.1
                  wr_omega
                sep_step; sep_step -- kBq, bW
                -- Check 6: `if N < kBq`
                sep_step
                · have hnot : ¬ θ (p, a, d) ≤ N := by
                    simp only [θ, folioApexThreshold, widthTestBound, max_le_iff]; wr_omega
                  rw [show (big - s1) + r = r + (big - s1) by wr_omega]
                  sep_apply Assn.free_add' (hp_1 + 1 + cW.length + (3 + 5 * N)) r (big - s1)
                  sep_step; sep_step; sep_run
                  rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                  sep_apply hfold_s1
                  sep_entail
                  unfold Tf folioApexFitsCost; dsimp only; wr_omega
                · sep_step -- skip
                  -- Check 7: `if N < bW`
                  sep_step
                  · have hnot : ¬ θ (p, a, d) ≤ N := by
                      simp only [θ, folioApexThreshold, folioApexWidthBound, max_le_iff]; wr_omega
                    rw [show (big - s1) + r = r + (big - s1) by wr_omega]
                    sep_apply Assn.free_add' (hp_1 + 1 + cW.length + (3 + 5 * N)) r (big - s1)
                    sep_step; sep_step; sep_run
                    rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                    sep_apply hfold_s1
                    sep_entail
                    unfold Tf folioApexFitsCost; dsimp only; wr_omega
                  · sep_step -- skip
                    -- Emit `(folioApexFormula p a d).encode` via `pEmitCap`
                    wr_set s2 := s1 + cDL.length + cDW.length + N
                    rw [show (big - s1) + r = cDL.length + (cDW.length + (N + ((big - s2) + r))) by wr_omega]
                    sep_apply Assn.free_add' (hp_1 + 1 + cW.length + (3 + 5 * N)) cDL.length (cDW.length + (N + ((big - s2) + r)))
                    sep_apply Assn.free_add' (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length) cDW.length (N + ((big - s2) + r))
                    sep_apply Assn.free_add' (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N ((big - s2) + r)
                    sep_step -- progDL
                    try subst hprogDL
                    sep_step from (hp_1 + 1 + cW.length + (3 + 5 * N)) -- lenDL
                    sep_step -- progDW
                    try subst hprogDW
                    sep_step from (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length) -- lenDW
                    sep_step; sep_step -- dynBuf, dynEnd
                    try subst hdynBuf
                    try subst hdynEnd
                    sep_apply free_le_block_f (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N
                    have hEmitDyn' := hEmitDyn
                    sep_step from (encodeTriple p a d, N) -- resDyn := pEmitCap(...)
                    clear hEmitDyn'
                    subst hresDyn
                    wr_set dynEnd0 := hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length + N
                    have hdynCode : folioApexDynCodeFn (encodeTriple p a d) = (folioApexFormula p a d).encode := by
                      unfold folioApexDynCodeFn; rw [decodeTriple_encodeTriple]
                    have hfold_s2pre :
                        Assn.list (hp_1 + 1) cW * Assn.block (hp_1 + 1 + cW.length) (3 + 5 * N) *
                        Assn.list (hp_1 + 1 + cW.length + (3 + 5 * N)) cDL *
                        Assn.list (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length) cDW ≤
                        Assn.block (hp_1 + 1) (cW.length + (3 + 5 * N) + cDL.length + cDW.length) := by
                      calc _ ≤ Assn.block (hp_1 + 1) cW.length * Assn.block (hp_1 + 1 + cW.length) (3 + 5 * N) *
                            Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N)) cDL.length *
                            Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length) cDW.length := by
                              repeat apply Assn.mul_le_mul_of_le
                              · exact Assn.list_le_block rfl
                              · exact le_rfl
                              · exact Assn.list_le_block rfl
                              · exact Assn.list_le_block rfl
                        _ = Assn.block (hp_1 + 1) (cW.length + (3 + 5 * N) + cDL.length + cDW.length) := by
                              rw [← Assn.block_add (hp_1 + 1) cW.length (3 + 5 * N),
                                show hp_1 + 1 + cW.length + (3 + 5 * N) = hp_1 + 1 + (cW.length + (3 + 5 * N)) by wr_omega,
                                ← Assn.block_add (hp_1 + 1) (cW.length + (3 + 5 * N)) cDL.length,
                                show hp_1 + 1 + (cW.length + (3 + 5 * N)) + cDL.length =
                                  hp_1 + 1 + (cW.length + (3 + 5 * N) + cDL.length) by wr_omega,
                                ← Assn.block_add (hp_1 + 1) (cW.length + (3 + 5 * N) + cDL.length) cDW.length]
                    have hfold_s2end :
                        Assn.block (hp_1 + 1) (cW.length + (3 + 5 * N) + cDL.length + cDW.length) *
                        Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N =
                        Assn.block (hp_1 + 1) (dynEnd0 - (hp_1 + 1)) := by
                      rw [show hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length =
                        hp_1 + 1 + (cW.length + (3 + 5 * N) + cDL.length + cDW.length) by wr_omega, ← Assn.block_add]
                      congr 1; dsimp [dynEnd0]; wr_omega
                    -- Check 8: `if resDyn == 0`
                    sep_step
                    · have hnotD : ¬ folioApexDynListMinCap p a d ≤ N := by
                        unfold folioApexDynListMinCap
                        by_contra hle; rw [ite_eq_left hle] at hcond_9; wr_omega
                      have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
                      have hnotD' : ¬ minListCap folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval
                          (encodeTriple p a d) ≤ N := hnotD
                      have hite_d0 :
                          (if minListCap folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval
                              (encodeTriple p a d) ≤ N then
                            Assn.list (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length)
                              (folioApexDynCodeFn (encodeTriple p a d)) *
                            Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length +
                              (folioApexDynCodeFn (encodeTriple p a d)).length)
                              (N - (folioApexDynCodeFn (encodeTriple p a d)).length)
                          else Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N) =
                          Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N :=
                        ite_eq_right hnotD'
                      sep_apply hite_d0
                      rw [show (big - s2) + r = r + (big - s2) by wr_omega]
                      sep_apply Assn.free_add' dynEnd0 r (big - s2)
                      sep_step; sep_step; sep_run
                      rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                      sep_apply hfold_s2pre
                      sep_apply hfold_s2end
                      sep_entail
                      unfold Tf folioApexFitsCost; dsimp only; rw [hdynCode]; wr_omega
                    · sep_step -- skip
                      have hmD_le : folioApexDynListMinCap p a d ≤ N := by
                        unfold folioApexDynListMinCap
                        by_contra hgt; rw [ite_eq_right hgt] at hcond_9; wr_omega
                      have hmD_le' : minListCap folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval
                          (encodeTriple p a d) ≤ N := hmD_le
                      have hite_d1 :
                          (if minListCap folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval
                              (encodeTriple p a d) ≤ N then
                            Assn.list (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length)
                              (folioApexDynCodeFn (encodeTriple p a d)) *
                            Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length +
                              (folioApexDynCodeFn (encodeTriple p a d)).length)
                              (N - (folioApexDynCodeFn (encodeTriple p a d)).length)
                          else Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N) =
                          Assn.list (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length)
                            (folioApexFormula p a d).encode *
                          Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length +
                            (folioApexFormula p a d).encode.length)
                            (N - (folioApexFormula p a d).encode.length) := by
                        rw [ite_eq_left hmD_le', hdynCode]
                      sep_apply hite_d1
                      rw [ite_eq_left hmD_le']
                      have hdynLen_le : (folioApexFormula p a d).encode.length ≤ N := by
                        have h1 : (folioApexDynCodeFn (encodeTriple p a d)).length ≤ folioApexDynListMinCap p a d := by
                          unfold folioApexDynListMinCap minListCap; exact le_trans (le_max_right _ _) (le_max_left _ _)
                        rw [hdynCode] at h1; wr_omega
                      sep_step -- dynLen := resDyn - 1
                      -- Emit `(apexGridBagFormula p).encode` via `pEmitCap`
                      wr_set s3 := s2 + cBL.length + cBW.length + N
                      rw [show (big - s2) + r = cBL.length + (cBW.length + (N + ((big - s3) + r))) by wr_omega]
                      sep_apply Assn.free_add' dynEnd0 cBL.length (cBW.length + (N + ((big - s3) + r)))
                      sep_apply Assn.free_add' (dynEnd0 + cBL.length) cBW.length (N + ((big - s3) + r))
                      sep_apply Assn.free_add' (dynEnd0 + cBL.length + cBW.length) N ((big - s3) + r)
                      sep_step -- progBL
                      try subst hprogBL
                      sep_step from dynEnd0 -- lenBL
                      sep_step -- progBW
                      try subst hprogBW
                      sep_step from (dynEnd0 + cBL.length) -- lenBW
                      sep_step; sep_step -- bagBuf, bagEnd
                      try subst hbagBuf
                      try subst hbagEnd
                      sep_apply free_le_block_f (dynEnd0 + cBL.length + cBW.length) N
                      sep_step from (p, N) -- resBag := pEmitCap(...)
                      subst hresBag
                      wr_set bagEnd0 := dynEnd0 + cBL.length + cBW.length + N
                      have hbagCode : folioApexBagCodeFn p = (apexGridBagFormula p).encode := rfl
                      have hseg_dyn :
                          Assn.list (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length)
                            (folioApexFormula p a d).encode *
                          Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length +
                            (folioApexFormula p a d).encode.length)
                            (N - (folioApexFormula p a d).encode.length) ≤
                          Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N := by
                        calc _ ≤ Assn.block _ (folioApexFormula p a d).encode.length * Assn.block _ _ :=
                              Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
                          _ = Assn.block _ N := by rw [← Assn.block_add]; congr 1; wr_omega
                      have hfold_s3pre :
                          Assn.list dynEnd0 cBL * Assn.list (dynEnd0 + cBL.length) cBW ≤
                          Assn.block dynEnd0 (cBL.length + cBW.length) := by
                        calc _ ≤ Assn.block dynEnd0 cBL.length * Assn.block (dynEnd0 + cBL.length) cBW.length :=
                              Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)
                          _ = Assn.block dynEnd0 (cBL.length + cBW.length) := (Assn.block_add ..).symm
                      have hfold_prefix :
                          Assn.block (hp_1 + 1) (cW.length + (3 + 5 * N) + cDL.length + cDW.length) *
                          Assn.block (hp_1 + 1 + cW.length + (3 + 5 * N) + cDL.length + cDW.length) N *
                          Assn.block dynEnd0 (cBL.length + cBW.length) *
                          Assn.block (dynEnd0 + cBL.length + cBW.length) N =
                          Assn.block (hp_1 + 1) (bagEnd0 - (hp_1 + 1)) := by
                        have h2 : Assn.block dynEnd0 (cBL.length + cBW.length) *
                            Assn.block (dynEnd0 + cBL.length + cBW.length) N =
                            Assn.block dynEnd0 (bagEnd0 - dynEnd0) := by
                          rw [show dynEnd0 + cBL.length + cBW.length = dynEnd0 + (cBL.length + cBW.length) by wr_omega,
                            ← Assn.block_add]
                          congr 1; dsimp [bagEnd0]; wr_omega
                        rw [hfold_s2end, mul_assoc, h2, block_merge_le_f (by dsimp [dynEnd0]; wr_omega) (by dsimp [bagEnd0]; wr_omega)]
                      -- Check 9: `if resBag == 0`
                      sep_step
                      · have hnotB : ¬ folioApexBagListMinCap p ≤ N := by
                          unfold folioApexBagListMinCap
                          by_contra hle; rw [ite_eq_left hle] at hcond_10; wr_omega
                        have hnot : ¬ θ (p, a, d) ≤ N := by simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
                        have hnotB' : ¬ minListCap folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p ≤ N := hnotB
                        have hite_b0 :
                            (if minListCap folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p ≤ N then
                              Assn.list (dynEnd0 + cBL.length + cBW.length) (folioApexBagCodeFn p) *
                              Assn.block (dynEnd0 + cBL.length + cBW.length + (folioApexBagCodeFn p).length)
                                (N - (folioApexBagCodeFn p).length)
                            else Assn.block (dynEnd0 + cBL.length + cBW.length) N) =
                            Assn.block (dynEnd0 + cBL.length + cBW.length) N :=
                          ite_eq_right hnotB'
                        sep_apply hite_b0
                        rw [show (big - s3) + r = r + (big - s3) by wr_omega]
                        sep_apply Assn.free_add' bagEnd0 r (big - s3)
                        sep_step; sep_step; sep_run
                        rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                        sep_apply hfold_s2pre
                        sep_apply hseg_dyn
                        sep_apply hfold_s3pre
                        sep_apply hfold_prefix
                        sep_entail
                        unfold Tf folioApexFitsCost; dsimp only; rw [hdynCode, hbagCode]; wr_omega
                      · sep_step -- skip
                        have hmB_le : folioApexBagListMinCap p ≤ N := by
                          unfold folioApexBagListMinCap
                          by_contra hgt; rw [ite_eq_right hgt] at hcond_10; wr_omega
                        have hmB_le' : minListCap folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p ≤ N := hmB_le
                        have hite_b1 :
                            (if minListCap folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p ≤ N then
                              Assn.list (dynEnd0 + cBL.length + cBW.length) (folioApexBagCodeFn p) *
                              Assn.block (dynEnd0 + cBL.length + cBW.length + (folioApexBagCodeFn p).length)
                                (N - (folioApexBagCodeFn p).length)
                            else Assn.block (dynEnd0 + cBL.length + cBW.length) N) =
                            Assn.list (dynEnd0 + cBL.length + cBW.length) (apexGridBagFormula p).encode *
                            Assn.block (dynEnd0 + cBL.length + cBW.length + (apexGridBagFormula p).encode.length)
                              (N - (apexGridBagFormula p).encode.length) :=
                          ite_eq_left hmB_le'
                        sep_apply hite_b1
                        rw [ite_eq_left hmB_le', hdynCode]
                        have hbagLen_le : (apexGridBagFormula p).encode.length ≤ N := by
                          have h1 : (folioApexBagCodeFn p).length ≤ folioApexBagListMinCap p := by
                            unfold folioApexBagListMinCap minListCap; exact le_trans (le_max_right _ _) (le_max_left _ _)
                          exact h1.trans hmB_le
                        sep_step -- bagLen := resBag - 1
                        -- All prefix thresholds hold! Now run the 3 sub-testers sequentially.
                        wr_set spD := dynFitsSpace d_dyn kDyn (a + 1) (folioApexFormula p a d).encode.length (N + 2)
                        wr_set spW := fitsSpace d_wt kDyn N
                        wr_set spB := fitsSpace2 d_bq kBq (apexGridBagFormula p).encode.length N
                        have hkBq_le_N : kBq ≤ N := by dsimp [kBq, widthTestBound]; wr_omega
                        have hspD_le : spD ≤ dynFitsSpace d_dyn N (a + 1) N (N + 2) :=
                          Nat.pow_le_pow_left (by wr_omega) _
                        have hspW_le : spW ≤ fitsSpace d_wt N N := Nat.pow_le_pow_left (by wr_omega) _
                        have hspB_le : spB ≤ fitsSpace2 d_bq N N N := Nat.pow_le_pow_left (by wr_omega) _
                        have hsub_fit : spD + spW + spB ≤ big - s3 := by wr_omega
                        have hseg_bag :
                            Assn.list (dynEnd0 + cBL.length + cBW.length) (apexGridBagFormula p).encode *
                            Assn.block (dynEnd0 + cBL.length + cBW.length + (apexGridBagFormula p).encode.length)
                              (N - (apexGridBagFormula p).encode.length) ≤
                            Assn.block (dynEnd0 + cBL.length + cBW.length) N := by
                          calc _ ≤ Assn.block _ (apexGridBagFormula p).encode.length * Assn.block _ _ :=
                                Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
                            _ = Assn.block _ N := by rw [← Assn.block_add]; congr 1; wr_omega
                        -- Fold `[hp_1 + 1, dynOut)` and `[dynEnd0, bagOut)` once right now so all 3 branches have tiny heaps!
                        sep_apply hfold_s2pre
                        sep_apply hfold_s3pre
                        -- 1. Call `pDynFits`
                        rw [show (big - s3) + r = spD + (spW + spB + (big - s3 - (spD + spW + spB)) + r) by wr_omega]
                        sep_step from (kDyn, a + 1, (folioApexFormula p a d).encode, N + 2,
                          spW + spB + (big - s3 - (spD + spW + spB)) + r)
                        sep_step -- ok1 := mem[bagEnd]
                        subst hok1
                        sep_step -- if ok1 == 0
                        · have hnotD_th : ¬ θ_dyn (kDyn, a + 1, (folioApexFormula p a d).encode) ≤ N + 2 := by
                            by_contra hle; rw [ite_eq_left hle] at hcond_11; wr_omega
                          have hnot : ¬ θ (p, a, d) ≤ N := by
                            dsimp only [kDyn] at hnotD_th; simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
                          rw [show spW + spB + (big - s3 - (spD + spW + spB)) + r =
                              r + (spW + spB + (big - s3 - (spD + spW + spB))) by wr_omega]
                          sep_apply Assn.free_add' end1 r (spW + spB + (big - s3 - (spD + spW + spB)))
                          sep_step; sep_step; sep_run
                          rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                          have hm1 : Assn.block bagEnd0 1 * Assn.block (bagEnd0 + 1) (end1 - (bagEnd0 + 1)) =
                              Assn.block bagEnd0 (end1 - bagEnd0) := by rw [← Assn.block_add]; congr 1; wr_omega
                          have hm1a : hp_1 + 1 ≤ bagEnd0 := by dsimp [bagEnd0, dynEnd0]; wr_omega
                          have hm1b : bagEnd0 ≤ end1 := by wr_omega
                          sep_apply hseg_dyn
                          sep_apply hseg_bag
                          sep_apply hfold_prefix
                          sep_apply pt_le_block1_f bagEnd0 _
                          sep_apply hm1
                          sep_apply block_merge_le_f (a := hp_1 + 1) (b := bagEnd0) (c := end1) hm1a hm1b
                          sep_entail
                          unfold Tf folioApexFitsCost; dsimp only [kDyn, kBq]; rw [hbagCode]; wr_omega
                        · sep_step -- skip
                          have hokD : θ_dyn (kDyn, a + 1, (folioApexFormula p a d).encode) ≤ N + 2 := by
                            by_contra hgt; rw [ite_eq_right hgt] at hcond_11; wr_omega
                          -- 2. Call `pWtFits`
                          rw [show spW + spB + (big - s3 - (spD + spW + spB)) + r =
                              spW + (spB + (big - s3 - (spD + spW + spB)) + r) by wr_omega]
                          sep_step from (kDyn, N, spB + (big - s3 - (spD + spW + spB)) + r)
                          sep_step -- ok2 := mem[end1]
                          subst hok2
                          sep_step -- if ok2 == 0
                          · have hnotW_th : ¬ θ_wt kDyn ≤ N := by
                              by_contra hle; rw [ite_eq_left hle] at hcond_12; wr_omega
                            have hnot : ¬ θ (p, a, d) ≤ N := by
                              dsimp only [kDyn] at hnotW_th; simp only [θ, folioApexThreshold, max_le_iff]; wr_omega
                            rw [show spB + (big - s3 - (spD + spW + spB)) + r =
                                r + (spB + (big - s3 - (spD + spW + spB))) by wr_omega]
                            sep_apply Assn.free_add' end2 r (spB + (big - s3 - (spD + spW + spB)))
                            sep_step; sep_step; sep_run
                            rw [hfail hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
                            have hm1 : Assn.block bagEnd0 1 * Assn.block (bagEnd0 + 1) (end1 - (bagEnd0 + 1)) =
                                Assn.block bagEnd0 (end1 - bagEnd0) := by rw [← Assn.block_add]; congr 1; wr_omega
                            have hm2 : Assn.block end1 1 * Assn.block (end1 + 1) (end2 - (end1 + 1)) =
                                Assn.block end1 (end2 - end1) := by rw [← Assn.block_add]; congr 1; wr_omega
                            have hm1a : hp_1 + 1 ≤ bagEnd0 := by dsimp [bagEnd0, dynEnd0]; wr_omega
                            have hm1b : bagEnd0 ≤ end1 := by wr_omega
                            have hm2a : hp_1 + 1 ≤ end1 := by wr_omega
                            have hm2b : end1 ≤ end2 := by wr_omega
                            sep_apply hseg_dyn
                            sep_apply hseg_bag
                            sep_apply hfold_prefix
                            sep_apply pt_le_block1_f bagEnd0 _
                            sep_apply hm1
                            sep_apply pt_le_block1_f end1 _
                            sep_apply hm2
                            sep_apply block_merge_le_f (a := hp_1 + 1) (b := bagEnd0) (c := end1) hm1a hm1b
                            sep_apply block_merge_le_f (a := hp_1 + 1) (b := end1) (c := end2) hm2a hm2b
                            sep_entail
                            unfold Tf folioApexFitsCost; dsimp only [kDyn, kBq]; rw [hbagCode]; wr_omega
                          · sep_step -- skip
                            have hokW : θ_wt kDyn ≤ N := by
                              by_contra hgt; rw [ite_eq_right hgt] at hcond_12; wr_omega
                            -- 3. Call `pBqFits`
                            -- match computed kBq register to widthTestBound kDyn
                            have hkBq_eq : kBq_1 = kBq := by dsimp only [kBq, widthTestBound]; wr_omega
                            sep_step from (kBq, (apexGridBagFormula p).encode, N,
                              (big - s3 - (spD + spW + spB)) + r)
                            sep_step -- ok3 := mem[end2]
                            subst hok3
                            rw [show (big - s3 - (spD + spW + spB)) + r = r + (big - s3 - (spD + spW + spB)) by wr_omega]
                            sep_apply Assn.free_add' end3 r (big - s3 - (spD + spW + spB))
                            sep_step -- mem[hp] := ok3
                            have hiff : (θ (p, a, d) ≤ N) ↔ θ_bq (kBq, (apexGridBagFormula p).encode) ≤ N := by
                              simp only [θ, folioApexThreshold, folioApexWidthBound, widthTestBound, max_le_iff]
                              dsimp only [kDyn, kBq, widthTestBound] at hokD hokW hcond_7 hcond_8 ⊢
                              constructor
                              · intro h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2
                              · intro hB; exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hpairAD, hpad_le, hmW_le,
                                  by wr_omega, by wr_omega, hmD_le, hmB_le, by wr_omega, hokW, hB⟩
                            have hpt_fin :
                                Assn.list hp_1 ((List.replicate 1 0).set 0
                                  (if θ_bq (kBq, (apexGridBagFormula p).encode) ≤ N then 1 else 0)) =
                                (hp_1 ↦ (if θ (p, a, d) ≤ N then 1 else 0)) := by
                              simp only [List.replicate, List.set, Assn.list_cons, Assn.list_nil, mul_one]
                              congr 1; exact if_congr hiff.symm rfl rfl
                            rw [hpt_fin]
                            sep_run
                            have hm1 : Assn.block bagEnd0 1 * Assn.block (bagEnd0 + 1) (end1 - (bagEnd0 + 1)) =
                                Assn.block bagEnd0 (end1 - bagEnd0) := by rw [← Assn.block_add]; congr 1; wr_omega
                            have hm2 : Assn.block end1 1 * Assn.block (end1 + 1) (end2 - (end1 + 1)) =
                                Assn.block end1 (end2 - end1) := by rw [← Assn.block_add]; congr 1; wr_omega
                            have hm3 : Assn.block end2 1 * Assn.block (end2 + 1) (end3 - (end2 + 1)) =
                                Assn.block end2 (end3 - end2) := by rw [← Assn.block_add]; congr 1; wr_omega
                            have hm1a : hp_1 + 1 ≤ bagEnd0 := by dsimp [bagEnd0, dynEnd0]; wr_omega
                            have hm1b : bagEnd0 ≤ end1 := by wr_omega
                            have hm2a : hp_1 + 1 ≤ end1 := by wr_omega
                            have hm2b : end1 ≤ end2 := by wr_omega
                            have hm3a : hp_1 + 1 ≤ end2 := by wr_omega
                            have hm3b : end2 ≤ end3 := by wr_omega
                            sep_apply hseg_dyn
                            sep_apply hseg_bag
                            sep_apply hfold_prefix
                            sep_apply pt_le_block1_f bagEnd0 _
                            sep_apply hm1
                            sep_apply pt_le_block1_f end1 _
                            sep_apply hm2
                            sep_apply pt_le_block1_f end2 _
                            sep_apply hm3
                            sep_apply block_merge_le_f (a := hp_1 + 1) (b := bagEnd0) (c := end1) hm1a hm1b
                            sep_apply block_merge_le_f (a := hp_1 + 1) (b := end1) (c := end2) hm2a hm2b
                            sep_apply block_merge_le_f (a := hp_1 + 1) (b := end2) (c := end3) hm3a hm3b
                            sep_entail
                            unfold Tf folioApexFitsCost; dsimp only [kDyn, kBq]; rw [hbagCode]; wr_omega

/-- Deterministic linkable module exporting `"folioApexBoundEntry"` and `"folioApexFitsEntry"`. -/
public noncomputable def folioApexFitsMod
    (sPair sPairCap sLoadW sLoadDL sLoadDW sLoadBL sLoadBW sEvalCap sEvalDbl sEmitCap
      sDynFits sWtFits sBqFits : String) : Module String :=
  ⟨[("folioApexBoundEntry", fun idx => folioApexBoundEntry (idx sPair) (idx sLoadW) (idx sEvalDbl)),
    ("folioApexFitsEntry", fun idx =>
      folioApexFitsEntry (idx sPairCap) (idx sLoadW) (idx sLoadDL) (idx sLoadDW) (idx sLoadBL) (idx sLoadBW)
        (idx sEvalCap) (idx sEmitCap) (idx sDynFits) (idx sWtFits) (idx sBqFits) folioApexMinBase)]⟩

public theorem folioApexFitsMod_noRand
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 : String) :
    (folioApexFitsMod s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13).NoRand := by
  unfold folioApexFitsMod; wram_no_rand

end FolioApexFits

end

end MinorDecomp
