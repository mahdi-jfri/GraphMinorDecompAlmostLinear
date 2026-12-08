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
import MinorDecomp.Wram.FastArithHook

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
open MinorDecomp.FolioApexMso MinorDecomp.FolioApexComputable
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
  let c1 := compileCode folioApexWidthCode
  let c2 := compileCode folioApexDynLenCode
  let c3 := compileCode folioApexDynWordCode
  let c4 := compileCode folioApexBagLenCode
  let c5 := compileCode folioApexBagWordCode
  max 2000
    (max (c1.length + c2.length + c3.length + c4.length + c5.length + 10)
      (max (listMax c1) (max (listMax c2) (max (listMax c3) (max (listMax c4) (listMax c5))))))

theorem folioApexMinBase_bounds :
    2000 ≤ folioApexMinBase ∧
    (compileCode folioApexWidthCode).length + (compileCode folioApexDynLenCode).length + (compileCode folioApexDynWordCode).length +
      (compileCode folioApexBagLenCode).length + (compileCode folioApexBagWordCode).length + 10 ≤ folioApexMinBase ∧
    (∀ v ∈ compileCode folioApexWidthCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ compileCode folioApexDynLenCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ compileCode folioApexDynWordCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ compileCode folioApexBagLenCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ compileCode folioApexBagWordCode, v ≤ folioApexMinBase) := by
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
  let cW := (compileCode folioApexWidthCode).length
  folioApexMinBase + p + a + d + encodeTriple p a d +
    prDoublingSpace mW + prDoublingCost mW + 10 * cW + 500

/-- Parameter-dependent emission overhead (independent of `N`) of `folioApexMainEntry`:
loading all five bytecode arrays and evaluating `kDyn`, `(folioApexFormula p a d).encode`,
and `(apexGridBagFormula p).encode` via doubling-cap evaluation. -/
noncomputable def folioApexParamOverhead (q : ℕ × ℕ × ℕ) : ℕ :=
  let p := q.1
  let a := q.2.1
  let d := q.2.2
  let pad := encodeTriple p a d
  let mW := folioApexWidthMinCap p a d
  let spD := prEmitListDoublingSpace folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval pad
  let ctD := prEmitListDoublingCost folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval pad
  let spB := prEmitListDoublingSpace folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p
  let ctB := prEmitListDoublingCost folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p
  let lD := (folioApexFormula p a d).encode.length
  let lB := (apexGridBagFormula p).encode.length
  20 * folioApexMinBase + p + a + d + pad + folioApexWidthBound q + folioApexKBq q +
    prDoublingSpace mW + prDoublingCost mW +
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

/-- Fixed polynomial domination exponent for `folioApexBudget`, `folioApexWidthBound`,
`folioApexBoundTime` above `folioApexThreshold`. -/
def folioApexBudgetExp (e_dyn e_wt e_bq : ℕ) : ℕ :=
  2 * e_dyn + e_wt + e_bq + 25

/-! ## Section 2: Computability, `AlmostLinear`, and polynomial-above-threshold proofs -/

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext ⟨a, b⟩; exact max_def a b
  rw [Primrec₂, h]
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst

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
  unfold folioApexBoundTime prDoublingSpace
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun q : ℕ × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hadd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hmW : Computable (fun q : ℕ × ℕ × ℕ => folioApexWidthMinCap q.1 q.2.1 q.2.2) := computable_folioApexWidthMinCap
  have hspW : Computable (fun q : ℕ × ℕ × ℕ => 6 + 8 * folioApexWidthMinCap q.1 q.2.1 q.2.2) :=
    hadd.comp (Computable.const 6) (hmul.comp (Computable.const 8) hmW)
  have hctW : Computable (fun q : ℕ × ℕ × ℕ => prDoublingCost (folioApexWidthMinCap q.1 q.2.1 q.2.2)) :=
    (computable_prDoublingCost Computable.id).comp hmW
  have hpad : Computable (fun q : ℕ × ℕ × ℕ => encodeTriple q.1 q.2.1 q.2.2) := primrec_encodeTriple.to_comp
  exact hadd.comp
    (hadd.comp
      (hadd.comp
        (hadd.comp
          (hadd.comp
            (hadd.comp
              (hadd.comp (hadd.comp (Computable.const folioApexMinBase) h1) h2) h3) hpad) hspW) hctW)
      (Computable.const (10 * (compileCode folioApexWidthCode).length)))
    (Computable.const 500)

private lemma computable_folioApexFormula_encode' :
    Computable (fun q : ℕ × ℕ × ℕ => (folioApexFormula q.1 q.2.1 q.2.2).encode) :=
  computable_folioApexFormula_encode

private lemma computable_apexGridBagFormula_encode' :
    Computable (fun q : ℕ × ℕ × ℕ => (apexGridBagFormula q.1).encode) :=
  computable_apexGridBagFormula_encode.comp Computable.fst

private lemma computable_folioApexParamOverhead : Computable folioApexParamOverhead := by
  unfold folioApexParamOverhead prEmitListDoublingSpace prEmitListDoublingCost prDoublingSpace
  have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.1) := Computable.fst
  have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun q : ℕ × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
  have hadd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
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
  have hlDfn : Computable (fun q : ℕ × ℕ × ℕ => (folioApexDynCodeFn (encodeTriple q.1 q.2.1 q.2.2)).length) :=
    Primrec.list_length.to_comp.comp (computable_folioApexDynCodeFn.comp hpad)
  have hlBfn : Computable (fun q : ℕ × ℕ × ℕ => (folioApexBagCodeFn q.1).length) :=
    Primrec.list_length.to_comp.comp (computable_folioApexBagCodeFn.comp h1)
  have hspW : Computable (fun q : ℕ × ℕ × ℕ => 6 + 8 * folioApexWidthMinCap q.1 q.2.1 q.2.2) :=
    hadd.comp (Computable.const 6) (hmul.comp (Computable.const 8) hmW)
  have hctW := (computable_prDoublingCost Computable.id).comp hmW
  have hspD : Computable (fun q : ℕ × ℕ × ℕ =>
      2 + (folioApexDynCodeFn (encodeTriple q.1 q.2.1 q.2.2)).length +
        ((folioApexDynCodeFn (encodeTriple q.1 q.2.1 q.2.2)).length + 1) *
          (6 + 8 * folioApexDynListMinCap q.1 q.2.1 q.2.2)) :=
    hadd.comp (hadd.comp (Computable.const 2) hlDfn)
      (hmul.comp (hadd.comp hlDfn (Computable.const 1))
        (hadd.comp (Computable.const 6) (hmul.comp (Computable.const 8) hmD)))
  have hctD : Computable (fun q : ℕ × ℕ × ℕ =>
      ((folioApexDynCodeFn (encodeTriple q.1 q.2.1 q.2.2)).length + 1) *
        (prDoublingCost (folioApexDynListMinCap q.1 q.2.1 q.2.2) + 120) + 120) :=
    hadd.comp
      (hmul.comp (hadd.comp hlDfn (Computable.const 1))
        (hadd.comp ((computable_prDoublingCost Computable.id).comp hmD) (Computable.const 120)))
      (Computable.const 120)
  have hspB : Computable (fun q : ℕ × ℕ × ℕ =>
      2 + (folioApexBagCodeFn q.1).length +
        ((folioApexBagCodeFn q.1).length + 1) * (6 + 8 * folioApexBagListMinCap q.1)) :=
    hadd.comp (hadd.comp (Computable.const 2) hlBfn)
      (hmul.comp (hadd.comp hlBfn (Computable.const 1))
        (hadd.comp (Computable.const 6) (hmul.comp (Computable.const 8) hmB)))
  have hctB : Computable (fun q : ℕ × ℕ × ℕ =>
      ((folioApexBagCodeFn q.1).length + 1) *
        (prDoublingCost (folioApexBagListMinCap q.1) + 120) + 120) :=
    hadd.comp
      (hmul.comp (hadd.comp hlBfn (Computable.const 1))
        (hadd.comp ((computable_prDoublingCost Computable.id).comp hmB) (Computable.const 120)))
      (Computable.const 120)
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
      rw [mul_left_comm 4 c0, mul_left_comm (32 * ss) c0]
      exact Nat.mul_le_mul_left c0 h1a
    have h2a : 4 * (4 * ss * N + 8) ≤ 32 * ss * (a + N + 1) := by wr_nlinarith
    have h2' : 4 * ((4 * ss * N + 8) * (dA + c0 + 1)) ≤ 32 * ss * ((a + N + 1) * (dA + c0 + 1)) := by
      rw [← mul_assoc 4, ← mul_assoc (32 * ss)]
      exact Nat.mul_le_mul_right _ h2a
    have h3' : 4 * ((4 * ss * N + 8) * 149) ≤ 2400 * ss * N + 5000 := by wr_nlinarith
    have h4' : 4 * (c0 * (ss * N + 2) + (4 * ss * N + 8) * (dA + c0 + 150)) =
        4 * (c0 * (ss * N + 2)) + 4 * ((4 * ss * N + 8) * (dA + c0 + 1)) + 4 * ((4 * ss * N + 8) * 149) :=
      (show ∀ x y z : ℕ, 4 * (x + y * (z + 150)) = 4 * x + 4 * (y * (z + 1)) + 4 * (y * 149) from
        fun _ _ _ => by ring) _ _ (dA + c0)
    have h5' : 32 * ss * (c0 * (a + N + 1 + 1) + (a + N + 1) * (dA + c0 + 1)) =
        32 * ss * (c0 * (a + N + 1 + 1)) + 32 * ss * ((a + N + 1) * (dA + c0 + 1)) :=
      mul_add _ _ _
    wr_omega
  -- Marker exit term bound
  wr_set wtM := cwt * (2 * (a + N) + (a * a + N) + 2)
  wr_set bqInM := 2 * (a + N) + (a * a + N) + wtM + 2
  have hwtM : wtM = cwt * (3 * N) + cwt * (2 * a + a * a + 2) := by
    dsimp only [wtM]
    rw [show 2 * (a + N) + (a * a + N) + 2 = 3 * N + (2 * a + a * a + 2) by wr_omega, mul_add]
  have hbqM : cbq * bqInM = cbq * (3 + 3 * cwt) * N + cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 2) := by
    dsimp only [bqInM]; rw [hwtM]
    exact (show ∀ c w a n : ℕ, c * (2 * (a + n) + (a * a + n) + (w * (3 * n) + w * (2 * a + a * a + 2)) + 2) =
      c * (3 + 3 * w) * n + c * (2 * a + a * a + w * (2 * a + a * a + 2) + 2) from
      fun _ _ _ _ => by ring) cbq cwt a N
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
        rw [← mul_assoc 129 3 N, ← mul_assoc 500 ss N]
        exact Nat.mul_le_mul_right N (by wr_omega)
      have ha2 : 129 * (2 * a + a * a + 2) ≤ 500 * (a * a + 2 * a + 4) := by wr_omega
      calc 129 * wtM = cwt * (129 * (3 * N) + 129 * (2 * a + a * a + 2)) := by
            rw [hwtM]; exact (show ∀ c x y : ℕ, 129 * (c * x + c * y) = c * (129 * x + 129 * y) from
              fun _ _ _ => by ring) cwt _ _
        _ ≤ cwt * (500 * (ss * N) + 500 * (a * a + 2 * a + 4)) := Nat.mul_le_mul_left cwt (Nat.add_le_add ha1 ha2)
        _ = 500 * cwt * (ss * N) + 500 * cwt * (a * a + 2 * a + 4) :=
            (show ∀ c x y : ℕ, c * (500 * x + 500 * y) = 500 * c * x + 500 * c * y from
              fun _ _ _ => by ring) cwt _ _
    have hbq_bound : 2 * (1 + cbq * bqInM) ≤
        10 * cbq * (3 + 3 * cwt) * N + 10 * cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) + 2 := by
      have h1 : cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 2) ≤
          cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) := Nat.mul_le_mul_left cbq (by wr_omega)
      have h2 : 10 * cbq * (3 + 3 * cwt) * N = 10 * (cbq * (3 + 3 * cwt) * N) := by simp only [mul_assoc]
      have h3 : 10 * cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4) =
          10 * (cbq * (2 * a + a * a + cwt * (2 * a + a * a + 2) + 4)) := by simp only [mul_assoc]
      rw [hbqM]; wr_omega
    have hlin_m :
        (5 + (6 + 5 * (a + N) + 2 * (a * a + N)) + 4 + (a * a + N + (a + N)) +
          (p * p + 1 + 1) + (a + N + 1) + (a + N) + N + (2 * (a + N) + 4 * p * p + 6)) +
        (35 * N + 220 * N + 850 * (a + N) + 250 * (a * a + N) + 550 * p * p + 2500) + 10 ≤
        1500 * N + 2000 * (a * a + a + p * p + 10) := by
      rw [hpp_mul, h550_mul]; wr_omega
    have hrhs_m : (10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 1500) * N =
        10 * cbq * (3 + 3 * cwt) * N + 20 * (p * p + 1) * N + 1500 * N := by
      rw [add_mul, add_mul]
    have hpp_n : (p * p + 1) * N ≤ 20 * (p * p + 1) * N := by
      rw [mul_assoc 20]; exact Nat.le_mul_of_pos_left _ (by decide)
    have hpp_a : (p * p + 1) * (a + 3) + 1 ≤ 20 * (p * p + 1) * (a + 4) := by
      have h1 : (p * p + 1) * (a + 3) ≤ (p * p + 1) * (a + 4) := Nat.mul_le_mul_left _ (by wr_omega)
      have h2 : 1 ≤ (p * p + 1) * (a + 4) := Nat.mul_pos (by wr_omega) (by wr_omega)
      have h3 : 20 * (p * p + 1) * (a + 4) = 20 * ((p * p + 1) * (a + 4)) := mul_assoc ..
      wr_omega
    wr_linarith only [hwt_bound, hbq_bound, hlin_m, hrhs_m, hpp_n, hpp_a, hwitM]
  have hglue :
      (a + 2) * (100 * (cwt * (ss * N + 2)) + 500 * (N + a + 2)) ≤
        (a + 2) * (100 * cwt * ss + 500) * N + (a + 2) * (200 * cwt + 500 * (a + 2)) :=
    le_of_eq ((show ∀ a c s n : ℕ,
      (a + 2) * (100 * (c * (s * n + 2)) + 500 * (n + a + 2)) =
      (a + 2) * (100 * c * s + 500) * n + (a + 2) * (200 * c + 500 * (a + 2)) from
      fun _ _ _ _ => by ring) a cwt ss N)
  have hcompwt : 200 * (cwt * (ss * N + 2)) ≤ 500 * cwt * ss * N + 500 * cwt * (a * a + 2 * a + 4) := by
    have h1 : 200 * (ss * N + 2) ≤ 500 * (ss * N) + 500 * (a * a + 2 * a + 4) := by
      wr_linarith only [Nat.zero_le (ss * N), Nat.zero_le (a * a), Nat.zero_le a]
    calc 200 * (cwt * (ss * N + 2)) = cwt * (200 * (ss * N + 2)) := mul_left_comm ..
      _ ≤ cwt * (500 * (ss * N) + 500 * (a * a + 2 * a + 4)) := Nat.mul_le_mul_left cwt h1
      _ = 500 * cwt * ss * N + 500 * cwt * (a * a + 2 * a + 4) := by
          rw [mul_add, ← mul_assoc cwt 500, ← mul_assoc cwt 500, mul_comm cwt 500, ← mul_assoc (500 * cwt)]
  have hlin_rest :
      (2400 * ss * N + 5000) + 4000 * (ss * N + a * a + p * p + 2) + 20000 ≤
        7000 * ss * N + 6000 * (a * a + p * p + 2) + 50000 := by
    wr_linarith only [Nat.zero_le (ss * N), Nat.zero_le (a * a), Nat.zero_le (p * p)]
  have hA_exp :
      (7000 * ss + (a + 2) * (100 * cwt * ss + 500) + 1000 * cwt * ss +
        10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 2000) * N =
      7000 * ss * N + (a + 2) * (100 * cwt * ss + 500) * N +
      (500 * cwt * (ss * N) + 500 * cwt * ss * N) +
      (10 * cbq * (3 + 3 * cwt) + 20 * (p * p + 1) + 1500) * N + 500 * N :=
    (show ∀ s b c x y n : ℕ,
      (7000 * s + b + 1000 * c * s + x + y + 2000) * n =
      7000 * s * n + b * n + (500 * c * (s * n) + 500 * c * s * n) + (x + y + 1500) * n + 500 * n from
      fun _ _ _ _ _ _ => by ring) ss _ cwt _ _ N
  wr_linarith only [hsw_tot, hmark, hglue, hcompwt, hlin_rest, hA_exp, Nat.zero_le N]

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
      unfold folioApexDynListMinCap prListCap; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : folioApexDynCodeFn (encodeTriple p a d) = (folioApexFormula p a d).encode := by
      unfold folioApexDynCodeFn; rw [decodeTriple_encodeTriple]
    rw [h2] at h1; wr_omega
  have hlB_le : (apexGridBagFormula p).encode.length ≤ M := by
    have h1 : (folioApexBagCodeFn p).length ≤ folioApexBagListMinCap p := by
      unfold folioApexBagListMinCap prListCap; exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans h1 (by wr_omega)
  have hM2_ge : 4000000 ≤ M ^ 2 := by
    rw [sq]; exact le_trans (by decide) (Nat.mul_le_mul hM2002 hM2002)
  have hM2_ge_2M : 2 * M ≤ M ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right M (by wr_omega)
  have hM2_ge_2002M : 2002 * M ≤ M ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right M hM2002
  have hdblCost_le : ∀ mcap, mcap ≤ M → prDoublingCost mcap ≤ M ^ 4 := fun mcap hm => by
    unfold prDoublingCost prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
    have hlog : Nat.log 2 (2 * mcap + 2) ≤ 2 * M + 2 :=
      le_trans (Nat.log_le_self 2 _) (by wr_omega)
    have h1 : Nat.log 2 (2 * mcap + 2) + 2 ≤ 3 * M := by wr_omega
    have h2 : 2 * mcap + 1 ≤ 3 * M := by wr_omega
    have h3 : 60 * (Nat.log 2 (2 * mcap + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80 ≤ 130 * M := by wr_omega
    have hrc : (2 * mcap + 1) * (60 * (Nat.log 2 (2 * mcap + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) + 120 + 60 ≤
        400 * M ^ 2 := by
      have hm1 := Nat.mul_le_mul h2 h3
      have heq1 : 3 * M * (130 * M) = 390 * M ^ 2 := by ring
      wr_linarith only [hm1, heq1, hM2_ge]
    have hmul := Nat.mul_le_mul h1 hrc
    have heq2 : 3 * M * (400 * M ^ 2) = 1200 * M ^ 3 := by ring
    have hM3_ge : 120 ≤ M ^ 3 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
    have hM4 : 1200 * M ^ 3 + 120 ≤ M ^ 4 := by
      calc 1200 * M ^ 3 + 120 ≤ 1201 * M ^ 3 := by wr_omega
        _ ≤ M * M ^ 3 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = M ^ 4 := by rw [← pow_succ']
    wr_linarith only [hmul, heq2, hM4]
  have hE := show folioApexBudgetExp e_dyn e_wt e_bq = 2 * e_dyn + e_wt + e_bq + 25 from rfl
  have hpow_mono : ∀ k, k ≤ folioApexBudgetExp e_dyn e_wt e_bq → M ^ k ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq :=
    fun k hk => Nat.pow_le_pow_right hM_pos hk
  -- 1. `folioApexWidthBound ≤ M ^ dSpace`
  have hwB_pow : folioApexWidthBound (p, a, d) ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq :=
    (show folioApexWidthBound (p, a, d) ≤ M ^ 1 by simp; wr_omega).trans (hpow_mono 1 (by wr_omega))
  -- 2. `folioApexBoundTime ≤ M ^ dSpace`
  have hbT_pow : folioApexBoundTime (p, a, d) ≤ M ^ folioApexBudgetExp e_dyn e_wt e_bq := by
    have hcW_le : (compileCode folioApexWidthCode).length ≤ folioApexMinBase := by
      have := folioApexMinBase_bounds.2.1; wr_omega
    have h1 : folioApexBoundTime (p, a, d) ≤ M ^ 5 := by
      unfold folioApexBoundTime prDoublingSpace; dsimp only
      have hct := hdblCost_le (folioApexWidthMinCap p a d) (by wr_omega)
      have hM5 : 30 * M + M ^ 4 + 600 ≤ M ^ 5 := by
        have hM2_le_4 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by wr_omega)
        calc 30 * M + M ^ 4 + 600 ≤ 2 * M ^ 4 := by wr_linarith only [hM2_ge, hM2_ge_2002M, hM2_le_4]
          _ ≤ M * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
          _ = M ^ 5 := by rw [← pow_succ']
      wr_linarith only [hmb, hpN, haN, hdN, hpadN, hcW_le, hmWN, hct, hM5, hM_def]
    exact h1.trans (hpow_mono 5 (by wr_omega))
  -- 3. `folioApexBudget ≤ M ^ dSpace`
  have hov_le : folioApexParamOverhead (p, a, d) ≤ M ^ 7 := by
    unfold folioApexParamOverhead prEmitListDoublingSpace prEmitListDoublingCost prDoublingSpace
    dsimp only
    have hctW := hdblCost_le (folioApexWidthMinCap p a d) (by wr_omega)
    have hctD := hdblCost_le (folioApexDynListMinCap p a d) (by wr_omega)
    have hctB := hdblCost_le (folioApexBagListMinCap p) (by wr_omega)
    have hlD' : (folioApexDynCodeFn (encodeTriple p a d)).length ≤ M := by
      unfold folioApexDynCodeFn; rw [decodeTriple_encodeTriple]; exact hlD_le
    have hlB' : (folioApexBagCodeFn p).length ≤ M := hlB_le
    have hD_sp : ((folioApexDynCodeFn (encodeTriple p a d)).length + 1) *
        (6 + 8 * folioApexDynListMinCap p a d) ≤ 20 * M ^ 2 := by
      have hm1 := Nat.mul_le_mul (show (folioApexDynCodeFn (encodeTriple p a d)).length + 1 ≤ 2 * M by wr_omega)
        (show 6 + 8 * folioApexDynListMinCap p a d ≤ 9 * M by wr_omega)
      have heq : 2 * M * (9 * M) = 18 * M ^ 2 := by ring
      wr_linarith only [hm1, heq, hM2_ge]
    have hB_sp : ((folioApexBagCodeFn p).length + 1) *
        (6 + 8 * folioApexBagListMinCap p) ≤ 20 * M ^ 2 := by
      have hm1 := Nat.mul_le_mul (show (folioApexBagCodeFn p).length + 1 ≤ 2 * M by wr_omega)
        (show 6 + 8 * folioApexBagListMinCap p ≤ 9 * M by wr_omega)
      have heq : 2 * M * (9 * M) = 18 * M ^ 2 := by ring
      wr_linarith only [hm1, heq, hM2_ge]
    have hD_mul : ((folioApexDynCodeFn (encodeTriple p a d)).length + 1) *
        (prDoublingCost (folioApexDynListMinCap p a d) + 120) ≤ (M + 1) * (M ^ 4 + 120) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hB_mul : ((folioApexBagCodeFn p).length + 1) *
        (prDoublingCost (folioApexBagListMinCap p) + 120) ≤ (M + 1) * (M ^ 4 + 120) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hM7 : 60 * M + 40 * M ^ 2 + M ^ 4 + 2 * ((M + 1) * (M ^ 4 + 120)) + 6000 ≤ M ^ 7 := by
      have h1 : M + 1 ≤ 2 * M := by wr_omega
      have h2 : M ^ 4 + 120 ≤ 2 * M ^ 4 := by
        have : 120 ≤ M ^ 4 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
        wr_omega
      have h3 : (M + 1) * (M ^ 4 + 120) ≤ 4 * M ^ 5 := by
        calc (M + 1) * (M ^ 4 + 120) ≤ (2 * M) * (2 * M ^ 4) := Nat.mul_le_mul h1 h2
          _ = 4 * M ^ 5 := (show ∀ x : ℕ, (2 * x) * (2 * x ^ 4) = 4 * x ^ 5 from fun _ => by ring) M
      have h4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have h5 : M ≤ M ^ 5 := Nat.le_self_pow (by wr_omega) M
      have h7 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM_pos (by wr_omega)
      calc 60 * M + 40 * M ^ 2 + M ^ 4 + 2 * ((M + 1) * (M ^ 4 + 120)) + 6000
          ≤ 150 * M ^ 5 := by wr_linarith only [h3, h4, h5, h7, hM2_ge]
        _ ≤ M ^ 2 * M ^ 5 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = M ^ 7 := (pow_add M 2 5).symm
    have hkBq_def : folioApexKBq (p, a, d) = kBq := rfl
    unfold folioApexDynListMinCap at hD_sp hD_mul
    unfold folioApexBagListMinCap at hB_sp hB_mul
    wr_linarith only [hmb, hpN, haN, hdN, hpadN, hwBN, hkBqN, hkBq_def, hmWN,
      hctW, hlD_le, hlD', hlB_le, hlB', hD_sp, hB_sp, hD_mul, hB_mul, hM7, hM_def]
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
      have h3 : 2 * M ^ 2 * M = 2 * M ^ 3 := by rw [mul_assoc, ← pow_succ]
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
        rw [mul_assoc 4 (a * a + a + 4) N]; wr_omega
      have h2 : (4 * (a * a + a + 4) * N + 8) * (dynAmortizedCost c0 (a + N + 1) + c0 + 150) ≤
          (12 * M ^ 3) * (3 * M ^ (2 * e_dyn + 1)) :=
        Nat.mul_le_mul h4ss hdynS
      have he1 : M ^ (2 * e_dyn) * (3 * M ^ 3) = 3 * M ^ (2 * e_dyn + 3) := by
        rw [mul_left_comm, ← pow_add]
      have he2 : (12 * M ^ 3) * (3 * M ^ (2 * e_dyn + 1)) = 36 * M ^ (2 * e_dyn + 4) := by
        rw [mul_assoc 12, mul_left_comm (M ^ 3) 3, ← mul_assoc 12 3, ← pow_add]
        congr 2; wr_omega
      have he3 : M ^ (2 * e_dyn + 3) ≤ M ^ (2 * e_dyn + 4) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have he4 : 156 * M ^ (2 * e_dyn + 4) ≤ M ^ (2 * e_dyn + 8) := by
        have h156 : 156 ≤ M ^ 4 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
        calc 156 * M ^ (2 * e_dyn + 4) ≤ M ^ 4 * M ^ (2 * e_dyn + 4) := Nat.mul_le_mul_right _ h156
          _ = M ^ (2 * e_dyn + 8) := by rw [← pow_add]; congr 1; wr_omega
      wr_linarith only [h1, h2, he1, he2, he3, he4]
    have hcompWt : cwt * ((a * a + a + 4) * N + 2) ≤ 3 * M ^ (e_wt + 3) := by
      calc cwt * ((a * a + a + 4) * N + 2) ≤ M ^ e_wt * (3 * M ^ 3) := Nat.mul_le_mul hcwt_M hssN
        _ = 3 * M ^ (e_wt + 3) := by rw [mul_left_comm, ← pow_add]
    have hglue : (a + 2) * (100 * (cwt * ((a * a + a + 4) * N + 2)) + 500 * (N + a + 2)) ≤
        M ^ (e_wt + 7) := by
      have ha2 : a + 2 ≤ 2 * M := by wr_omega
      have h500 : 500 * (N + a + 2) ≤ 1000 * M := by wr_omega
      have h1000 : 1000 * M ≤ 1000 * M ^ (e_wt + 3) :=
        Nat.mul_le_mul_left 1000 (Nat.le_self_pow (Nat.succ_ne_zero _) M)
      have h1 : (a + 2) * (100 * (cwt * ((a * a + a + 4) * N + 2)) + 500 * (N + a + 2)) ≤
          (2 * M) * (1300 * M ^ (e_wt + 3)) := Nat.mul_le_mul ha2 (by wr_linarith only [hcompWt, h500, h1000])
      have he1 : (2 * M) * (1300 * M ^ (e_wt + 3)) = 2600 * M ^ (e_wt + 4) := by
        rw [show e_wt + 4 = (e_wt + 3) + 1 by wr_omega, pow_succ]
        exact (show ∀ x y : ℕ, (2 * x) * (1300 * y) = 2600 * (y * x) from fun _ _ => by ring) M _
      have he2 : 2600 * M ^ (e_wt + 4) ≤ M ^ (e_wt + 7) := by
        have h2600 : 2600 ≤ M ^ 3 := le_trans (by wr_omega) (Nat.pow_le_pow_right hM_pos (by wr_omega : 2 ≤ 3))
        calc 2600 * M ^ (e_wt + 4) ≤ M ^ 3 * M ^ (e_wt + 4) := Nat.mul_le_mul_right _ h2600
          _ = M ^ (e_wt + 7) := by rw [← pow_add]; congr 1; wr_omega
      wr_linarith only [h1, he1, he2]
    have hwtM : cwt * (2 * (a + N) + (a * a + N) + 2) ≤ 3 * M ^ (e_wt + 2) := by
      have h1 : 2 * (a + N) + (a * a + N) + 2 ≤ 3 * M ^ 2 := by
        have : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
        wr_omega
      calc cwt * (2 * (a + N) + (a * a + N) + 2) ≤ M ^ e_wt * (3 * M ^ 2) := Nat.mul_le_mul hcwt_M h1
        _ = 3 * M ^ (e_wt + 2) := by rw [mul_left_comm, ← pow_add]
    have hbqM : cbq * (2 * (a + N) + (a * a + N) + cwt * (2 * (a + N) + (a * a + N) + 2) + 2) ≤
        6 * M ^ (e_wt + e_bq + 2) := by
      have h1 : 2 * (a + N) + (a * a + N) + 2 ≤ 3 * M ^ (e_wt + 2) := by
        have : a * a ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
        have : 3 * M ^ 2 ≤ 3 * M ^ (e_wt + 2) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hM_pos (by wr_omega))
        wr_omega
      calc cbq * (2 * (a + N) + (a * a + N) + cwt * (2 * (a + N) + (a * a + N) + 2) + 2)
          ≤ M ^ e_bq * (6 * M ^ (e_wt + 2)) := Nat.mul_le_mul hcbq_M (by wr_omega)
        _ = 6 * M ^ (e_wt + e_bq + 2) := by rw [mul_left_comm, ← pow_add]; congr 2; wr_omega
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
      have hwit2 : (2 * M ^ 2) * (2 * M) = 4 * M ^ 3 := by
        rw [mul_assoc 2, mul_left_comm (M ^ 2) 2, ← mul_assoc 2 2, ← pow_succ]; rfl
      have hM3_b : M ^ 3 ≤ M ^ (e_wt + e_bq + 3) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have hM2_b : M ^ (e_wt + 2) ≤ M ^ (e_wt + e_bq + 3) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have hMbq_b : M ^ (e_wt + e_bq + 2) ≤ M ^ (e_wt + e_bq + 3) := Nat.pow_le_pow_right hM_pos (by wr_omega)
      have hfin : 4000 * M ^ (e_wt + e_bq + 3) ≤ M ^ (e_wt + e_bq + 7) := by
        have h4000 : 4000 ≤ M ^ 4 := le_trans (by wr_omega) (Nat.pow_le_pow_right hM_pos (by wr_omega : 2 ≤ 4))
        calc 4000 * M ^ (e_wt + e_bq + 3) ≤ M ^ 4 * M ^ (e_wt + e_bq + 3) := Nat.mul_le_mul_right _ h4000
          _ = M ^ (e_wt + e_bq + 7) := by rw [← pow_add]; congr 1; wr_omega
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
          _ = M ^ (e_wt + 7) := by rw [← pow_add]; congr 1; wr_omega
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
wram_def folioApexBoundEntry (pPair pLoadW pEvalDbl lenW : ℕ) (p, a, d, hp) {
  ad := pPair(a, d)
  pad := pPair(p, ad)
  progW := hp + 1
  zW := pLoadW(progW)
  resHp := progW + lenW
  endPtr := pEvalDbl(progW, pad, resHp)
  kDyn := mem[resHp]
  mem[hp] := 3 * kDyn + a + 2
  return endPtr
}

private lemma pt_le_block1_f (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  rw [← Assn.list_singleton]; exact Assn.list_le_block rfl

theorem folioApexBoundEntry_meets {w : ℕ} {prog : Program} {f pPair pLoadW pEvalDbl : ℕ}
    (hp : prog.procs[f]? = some (folioApexBoundEntry pPair pLoadW pEvalDbl (compileCode folioApexWidthCode).length))
    (hPair : Meets w prog pPair (wramPairSpec w))
    (hLoadW : Meets w prog pLoadW
      ((partrecEmitConstSpec w (compileCode folioApexWidthCode)).withCost fun _ _ =>
        6 * (compileCode folioApexWidthCode).length + 10))
    (hEvalDbl : Meets w prog pEvalDbl
      ((prRunDoublingSpec w folioApexWidthCode folioApexWidthCode_eval).withCost fun x _ =>
        prDoublingCost (codeCap folioApexWidthCode
          (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩) x.1))) :
    Meets w prog f (folioApexBoundSpec w folioApexWidthBound folioApexBoundTime) := by
  sep_enter ⟨p, a, d, r⟩ with hbW hfit
  have hmb := folioApexMinBase_bounds
  wr_set cW := compileCode folioApexWidthCode
  wr_set pad := encodeTriple p a d
  wr_set mW := folioApexWidthMinCap p a d
  wr_set spW := prDoublingSpace mW
  wr_set T := folioApexBoundTime (p, a, d)
  have hT_def : T = folioApexMinBase + p + a + d + pad + spW + prDoublingCost mW + 10 * cW.length + 500 := rfl
  have hcW_eq : (compileCode folioApexWidthCode).length = cW.length := rfl
  have hw10 : 10 < 2 ^ w := by wr_omega
  have hpairAD_le : Nat.pair a d ≤ pad := Nat.right_le_pair p (Nat.pair a d)
  have hpad_w : Nat.pair p (Nat.pair a d) < 2 ^ w := by change pad < 2 ^ w; wr_omega
  have hcW_w : ∀ v ∈ cW, v < 2 ^ w := fun v hv => lt_of_le_of_lt (hmb.2.2.1 v hv) (by wr_omega)
  have h3k_w : 3 * folioApexWidth p a d + a + 2 < 2 ^ w := by simpa [folioApexWidthBound] using hbW
  have hmW_eq : codeCap folioApexWidthCode
      (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩) pad = mW := rfl
  have hspW_eq : prDoublingSpace (codeCap folioApexWidthCode
      (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩) pad) = spW := rfl
  have hfn_eq : folioApexWidthFn pad = folioApexWidth p a d := by
    simp [folioApexWidthFn, pad, decodeTriple_encodeTriple]
  -- Split free memory `[hp, hp + T + r)` into `1`, `cW.length`, `spW + (r + (T - (1 + cW.length + spW)))`
  have hrem_split : T + r = 1 + (cW.length + (spW + (r + (T - (1 + cW.length + spW))))) := by wr_omega
  rw [hrem_split]
  sep_apply Assn.free_add' hp_1 1 (cW.length + (spW + (r + (T - (1 + cW.length + spW)))))
  sep_apply Assn.free_add' (hp_1 + 1) cW.length (spW + (r + (T - (1 + cW.length + spW))))
  sep_step from (a, d)
  sep_step from (p, Nat.pair a d)
  have hpad_eq : pad_1 = pad := by assumption
  sep_step -- progW := hp + 1
  sep_step from ()
  sep_step -- resHp := progW + lenW
  have h6mW : 6 * mW + 10 < 2 ^ w := by dsimp only [spW, prDoublingSpace] at hT_def; wr_omega
  have hres_free :
      Assn.free (hp_1 + 1 + cW.length) (spW + (r + (T - (1 + cW.length + spW)))) =
      Assn.free (hp_1 + 1 + cW.length)
        (prDoublingSpace (codeCap folioApexWidthCode
          (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩) pad) +
          (r + (T - (1 + cW.length + spW)))) := rfl
  have hres_w : resHp + prDoublingSpace (codeCap folioApexWidthCode
      (fun n => ⟨folioApexWidthFn n, by rw [folioApexWidthCode_eval]; exact Part.mem_some _⟩) pad) +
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
  rw [hmW_eq]
  wr_omega

/-! ## Section 4: Threshold tester entry (`folioApexFitsEntry`) and `folioApexFitsMod` -/

/-- Threshold tester entry forwarding to the universal `Wram.partrecFits3_of_computable` tester. -/
wram_def folioApexFitsEntry (pFits : ℕ) (p, a, d, N, hp) {
  v := pFits(p, a, d, N, hp)
  return v
}

theorem folioApexFitsEntry_meets {w dFits : ℕ} {prog : Program} {f pFits : ℕ}
    {θ : ℕ × ℕ × ℕ → ℕ} {T_f : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (folioApexFitsEntry pFits))
    (hFits : Meets w prog pFits (thresholdFitsSpec3 w θ dFits T_f)) :
    Meets w prog f (thresholdFitsSpec3 w θ dFits (fun q N => T_f q N + 30)) := by
  sep_enter ⟨p, a, d, N, r⟩ with hhp
  sep_step from (p, a, d, N, r)
  sep_run

/-- Deterministic linkable module exporting `"folioApexBoundEntry"` and `"folioApexFitsEntry"`. -/
public noncomputable def folioApexFitsMod
    (sPair sLoadW sEvalDbl sFits : String) : Module String :=
  ⟨[("folioApexBoundEntry", fun idx =>
      folioApexBoundEntry (idx sPair) (idx sLoadW) (idx sEvalDbl) (compileCode folioApexWidthCode).length),
    ("folioApexFitsEntry", fun idx => folioApexFitsEntry (idx sFits))]⟩

public theorem folioApexFitsMod_noRand (s1 s2 s3 s4 : String) :
    (folioApexFitsMod s1 s2 s3 s4).NoRand := by
  unfold folioApexFitsMod; wram_no_rand

end FolioApexFits

end

end MinorDecomp
