module

public import Mathlib.Computability.PartrecCode
public import MinorDecomp.Drivers.AlmostLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Flat-table stack machine for `Nat.Partrec.Code`

This file defines a deterministic, resource-capped call-stack machine that executes any compiled
`Nat.Partrec.Code` using only elementary natural-number arithmetic (`+`, `-`, `*`, `Nat.pair`,
`Nat.unpair`):

1. **`compileCode c : List ℕ`:** flattens a `Nat.Partrec.Code` tree into a list of 3-word node
   records `[tag, child1, child2]`, rooted at node index `0`, with the structural lookup predicate
   `CodeAt tbl idx c`.
2. **`stepEval tbl cap st` and `runCode tbl cap x`:** runs at most `cap` steps of an explicit
   call stack with stack depth `≤ cap` and every intermediate value `≤ cap`, returning `some v`
   iff execution terminates within the cap.
3. **Soundness, completeness, and monotonicity:**
   - `runCode_sound`: `runCode (compileCode c) cap x = some v → v ∈ c.eval x`.
   - `runCode_mono`: `cap₁ ≤ cap₂ → runCode tbl cap₁ x = some v → runCode tbl cap₂ x = some v`.
   - `exists_runCode_some`: `v ∈ c.eval x → ∃ cap, runCode (compileCode c) cap x = some v`.
4. **Computable minimal cap `codeCap`:** for every total `c : Nat.Partrec.Code` (computing a
   total `f : ℕ → ℕ`), `codeCap c x` is the least `cap` with `runCode (compileCode c) cap x = some (f x)`,
   satisfies `f x ≤ codeCap c x`, and is `Computable`.
5. **Log-linear `AlmostLinear` closure:** `AlmostLinear.mul_log` and `AlmostLinear.linear_log`.
-/

namespace MinorDecomp

open Nat.Partrec

@[expose] public section

/-! ## Section 1: Compiling `Nat.Partrec.Code` to a flat 3-word node table -/

/-- Number of AST nodes in a `Nat.Partrec.Code`. -/
def codeSize : Code → ℕ
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos (c : Code) : 1 ≤ codeSize c := by
  cases c <;> simp [codeSize] <;> omega

/-- Compile `c` into a flat list of 3-word node entries `[tag, c1, c2]` starting at node index `base`. -/
def compileAux (base : ℕ) : Code → List ℕ
  | .zero => [0, 0, 0]
  | .succ => [1, 0, 0]
  | .left => [2, 0, 0]
  | .right => [3, 0, 0]
  | .pair cf cg =>
      [4, base + 1, base + 1 + codeSize cf] ++
        compileAux (base + 1) cf ++ compileAux (base + 1 + codeSize cf) cg
  | .comp cf cg =>
      [5, base + 1, base + 1 + codeSize cf] ++
        compileAux (base + 1) cf ++ compileAux (base + 1 + codeSize cf) cg
  | .prec cf cg =>
      [6, base + 1, base + 1 + codeSize cf] ++
        compileAux (base + 1) cf ++ compileAux (base + 1 + codeSize cf) cg
  | .rfind' cf =>
      [7, base + 1, 0] ++ compileAux (base + 1) cf

/-- Flat 3-word node table for `c`, rooted at node index `0`. -/
def compileCode (c : Code) : List ℕ := compileAux 0 c

theorem compileAux_length (base : ℕ) (c : Code) : (compileAux base c).length = 3 * codeSize c := by
  induction c generalizing base with
  | zero | succ | left | right => simp [compileAux, codeSize]
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
      simp only [compileAux, codeSize, List.length_append, List.length_cons, List.length_nil, ihf, ihg]
      omega
  | rfind' cf ihf =>
      simp only [compileAux, codeSize, List.length_append, List.length_cons, List.length_nil, ihf]
      omega

theorem compileCode_length (c : Code) : (compileCode c).length = 3 * codeSize c :=
  compileAux_length 0 c

/-- Structural lookup relation: node index `idx` in `tbl` represents `c`. -/
def CodeAt (tbl : List ℕ) (idx : ℕ) : Code → Prop
  | .zero => 3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 0
  | .succ => 3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 1
  | .left => 3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 2
  | .right => 3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 3
  | .pair cf cg =>
      3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 4 ∧
      CodeAt tbl (tbl.getD (3 * idx + 1) 0) cf ∧ CodeAt tbl (tbl.getD (3 * idx + 2) 0) cg
  | .comp cf cg =>
      3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 5 ∧
      CodeAt tbl (tbl.getD (3 * idx + 1) 0) cf ∧ CodeAt tbl (tbl.getD (3 * idx + 2) 0) cg
  | .prec cf cg =>
      3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 6 ∧
      CodeAt tbl (tbl.getD (3 * idx + 1) 0) cf ∧ CodeAt tbl (tbl.getD (3 * idx + 2) 0) cg
  | .rfind' cf =>
      3 * idx + 2 < tbl.length ∧ tbl.getD (3 * idx) 0 = 7 ∧
      CodeAt tbl (tbl.getD (3 * idx + 1) 0) cf

theorem CodeAt.lt_length {tbl : List ℕ} {idx : ℕ} {c : Code} (h : CodeAt tbl idx c) :
    3 * idx + 2 < tbl.length := by
  cases c <;> exact h.1

private lemma list_getD_eq_getElem {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.getD k 0 = l[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private lemma getD_append_slice {pre mid suf : List ℕ} {k : ℕ}
    (hk1 : pre.length ≤ k) (hk2 : k < pre.length + mid.length) :
    (pre ++ mid ++ suf).getD k 0 = mid.getD (k - pre.length) 0 := by
  have h1 : k < (pre ++ mid).length := by simp only [List.length_append]; exact hk2
  rw [list_getD_eq_getElem (by simp only [List.length_append]; omega),
      List.getElem_append_left h1,
      List.getElem_append_right hk1,
      list_getD_eq_getElem (by omega)]

private lemma codeAt_binary_step {pre suf : List ℕ} {base tag : ℕ} {cf cg : Code}
    (hpre : pre.length = 3 * base)
    (ihf : ∀ pre' suf' base', pre'.length = 3 * base' → CodeAt (pre' ++ compileAux base' cf ++ suf') base' cf)
    (ihg : ∀ pre' suf' base', pre'.length = 3 * base' → CodeAt (pre' ++ compileAux base' cg ++ suf') base' cg) :
    let mid := [tag, base + 1, base + 1 + codeSize cf] ++
      compileAux (base + 1) cf ++ compileAux (base + 1 + codeSize cf) cg
    let tbl := pre ++ mid ++ suf
    3 * base + 2 < tbl.length ∧
    tbl.getD (3 * base) 0 = tag ∧
    CodeAt tbl (tbl.getD (3 * base + 1) 0) cf ∧
    CodeAt tbl (tbl.getD (3 * base + 2) 0) cg := by
  intro mid tbl
  have hsf := codeSize_pos cf
  have hsg := codeSize_pos cg
  have hlf := compileAux_length (base + 1) cf
  have hlg := compileAux_length (base + 1 + codeSize cf) cg
  have hmid_len : mid.length = 3 + 3 * codeSize cf + 3 * codeSize cg := by
    simp only [mid, List.length_append, List.length_cons, List.length_nil, hlf, hlg]
  have hlt : 3 * base + 2 < tbl.length := by
    simp only [tbl, List.length_append, hpre, hmid_len]; omega
  have hhdr : ∀ j < 3, tbl.getD (3 * base + j) 0 = mid.getD j 0 := by
    intro j hj
    have h0 := getD_append_slice (pre := pre) (mid := mid) (suf := suf) (k := 3 * base + j)
      (by omega) (by omega)
    rw [h0, hpre, Nat.add_sub_cancel_left]
  have h0 := hhdr 0 (by omega)
  have h1 := hhdr 1 (by omega)
  have h2 := hhdr 2 (by omega)
  simp only [mid, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ] at h0 h1 h2
  refine ⟨hlt, h0, ?_, ?_⟩
  · rw [h1]
    have heq : tbl = (pre ++ [tag, base + 1, base + 1 + codeSize cf]) ++ compileAux (base + 1) cf ++
        (compileAux (base + 1 + codeSize cf) cg ++ suf) := by
      simp only [tbl, mid, List.append_assoc]
    rw [heq]
    exact ihf _ _ (base + 1) (by simp [hpre]; omega)
  · rw [h2]
    have heq : tbl = (pre ++ [tag, base + 1, base + 1 + codeSize cf] ++ compileAux (base + 1) cf) ++
        compileAux (base + 1 + codeSize cf) cg ++ suf := by
      simp only [tbl, mid, List.append_assoc]
    rw [heq]
    exact ihg _ _ (base + 1 + codeSize cf) (by simp [hpre, hlf]; omega)

theorem codeAt_compileAux_slice (pre suf : List ℕ) (base : ℕ) (c : Code)
    (hpre : pre.length = 3 * base) :
    CodeAt (pre ++ compileAux base c ++ suf) base c := by
  induction c generalizing pre suf base with
  | zero =>
      refine ⟨by simp [compileAux, hpre], ?_⟩
      simp [compileAux, hpre]
  | succ =>
      refine ⟨by simp [compileAux, hpre], ?_⟩
      simp [compileAux, hpre]
  | left =>
      refine ⟨by simp [compileAux, hpre], ?_⟩
      simp [compileAux, hpre]
  | right =>
      refine ⟨by simp [compileAux, hpre], ?_⟩
      simp [compileAux, hpre]
  | pair cf cg ihf ihg => exact codeAt_binary_step (tag := 4) hpre ihf ihg
  | comp cf cg ihf ihg => exact codeAt_binary_step (tag := 5) hpre ihf ihg
  | prec cf cg ihf ihg => exact codeAt_binary_step (tag := 6) hpre ihf ihg
  | rfind' cf ihf =>
      have hsf := codeSize_pos cf
      have hlf := compileAux_length (base + 1) cf
      have hlt : 3 * base + 2 < (pre ++ compileAux base (.rfind' cf) ++ suf).length := by
        simp only [compileAux, List.length_append, List.length_cons, List.length_nil, hpre, hlf]
        omega
      have hhdr : ∀ j < 3, (pre ++ compileAux base (.rfind' cf) ++ suf).getD (3 * base + j) 0 =
          (compileAux base (.rfind' cf)).getD j 0 := by
        intro j hj
        have h0 := getD_append_slice (pre := pre) (mid := compileAux base (.rfind' cf)) (suf := suf)
          (k := 3 * base + j) (by omega) (by rw [compileAux_length]; simp only [codeSize]; omega)
        rw [h0, hpre, Nat.add_sub_cancel_left]
      have h0 : (pre ++ compileAux base (.rfind' cf) ++ suf).getD (3 * base) 0 = 7 := by
        simpa [compileAux] using hhdr 0 (by omega)
      have h1 : (pre ++ compileAux base (.rfind' cf) ++ suf).getD (3 * base + 1) 0 = base + 1 := by
        simpa [compileAux] using hhdr 1 (by omega)
      refine ⟨hlt, h0, ?_⟩
      rw [h1]
      have heq : pre ++ compileAux base (.rfind' cf) ++ suf =
          (pre ++ [7, base + 1, 0]) ++ compileAux (base + 1) cf ++ suf := by
        simp only [compileAux, List.append_assoc]
      rw [heq]
      exact ihf (pre ++ [7, base + 1, 0]) suf (base + 1) (by simp [hpre]; omega)

theorem codeAt_compileCode (c : Code) : CodeAt (compileCode c) 0 c := by
  have h := codeAt_compileAux_slice [] [] 0 c rfl
  simpa [compileCode] using h

/-! ## Section 2: Capped call-stack machine -/

/-- One frame `(node, arg, phase, saved)` on the call stack. -/
abbrev EvalFrame := ℕ × ℕ × ℕ × ℕ

/-- State of the capped call-stack evaluator:
* `mode = 0`: evaluate top frame of `stack`,
* `mode = 1`: return `retVal` to top frame of `stack` (or finish if `stack = []`),
* `mode = 2`: terminated with output `retVal`,
* `mode = 3`: failed (cap exceeded). -/
structure EvalState where
  mode : ℕ
  retVal : ℕ
  stack : List EvalFrame
  deriving DecidableEq

/-- Failed state constant. -/
def failState : EvalState := ⟨3, 0, []⟩

/-- Mode-0 transition on top frame `(node, arg, phase, saved) :: rest`. -/
def stepMode0 (tbl : List ℕ) (cap : ℕ) (fr : EvalFrame) (rest : List EvalFrame) : EvalState :=
  let node := fr.1
  let arg := fr.2.1
  let tag := tbl.getD (3 * node) 0
  let c1 := tbl.getD (3 * node + 1) 0
  let c2 := tbl.getD (3 * node + 2) 0
  match tag with
  | 0 => ⟨1, 0, rest⟩
  | 1 => if arg + 1 ≤ cap then ⟨1, arg + 1, rest⟩ else failState
  | 2 => ⟨1, (Nat.unpair arg).1, rest⟩
  | 3 => ⟨1, (Nat.unpair arg).2, rest⟩
  | 4 => if rest.length + 2 ≤ cap then ⟨0, 0, (c1, arg, 0, 0) :: (node, arg, 1, 0) :: rest⟩ else failState
  | 5 => if rest.length + 2 ≤ cap then ⟨0, 0, (c2, arg, 0, 0) :: (node, arg, 1, 0) :: rest⟩ else failState
  | 6 =>
      let p := Nat.unpair arg
      if p.2 = 0 then ⟨0, 0, (c1, p.1, 0, 0) :: rest⟩
      else
        let arg' := Nat.pair p.1 (p.2 - 1)
        if rest.length + 2 ≤ cap ∧ arg' ≤ cap then
          ⟨0, 0, (node, arg', 0, 0) :: (node, arg, 1, 0) :: rest⟩
        else failState
  | _ => if rest.length + 2 ≤ cap then ⟨0, 0, (c1, arg, 0, 0) :: (node, arg, 1, 0) :: rest⟩ else failState

/-- Mode-1 transition returning `v` to top frame `(node, arg, phase, saved) :: rest`. -/
def stepMode1 (tbl : List ℕ) (cap v : ℕ) (fr : EvalFrame) (rest : List EvalFrame) : EvalState :=
  let node := fr.1
  let arg := fr.2.1
  let phase := fr.2.2.1
  let saved := fr.2.2.2
  let tag := tbl.getD (3 * node) 0
  let c1 := tbl.getD (3 * node + 1) 0
  let c2 := tbl.getD (3 * node + 2) 0
  match tag with
  | 4 =>
      if phase = 1 then
        if rest.length + 2 ≤ cap then ⟨0, 0, (c2, arg, 0, 0) :: (node, arg, 2, v) :: rest⟩ else failState
      else
        let r := Nat.pair saved v
        if r ≤ cap then ⟨1, r, rest⟩ else failState
  | 5 => ⟨0, 0, (c1, v, 0, 0) :: rest⟩
  | 6 =>
      let p := Nat.unpair arg
      let p1 := Nat.pair (p.2 - 1) v
      let p2 := Nat.pair p.1 p1
      if p1 ≤ cap ∧ p2 ≤ cap then ⟨0, 0, (c2, p2, 0, 0) :: rest⟩ else failState
  | _ =>
      let p := Nat.unpair arg
      if v = 0 then ⟨1, p.2, rest⟩
      else
        let m1 := p.2 + 1
        let p' := Nat.pair p.1 m1
        if m1 ≤ cap ∧ p' ≤ cap then ⟨0, 0, (node, p', 0, 0) :: rest⟩ else failState

/-- Single deterministic step of the capped call-stack machine. -/
def stepEval (tbl : List ℕ) (cap : ℕ) (st : EvalState) : EvalState :=
  match st.mode with
  | 0 => match st.stack with | [] => failState | fr :: rest => stepMode0 tbl cap fr rest
  | 1 => match st.stack with | [] => ⟨2, st.retVal, []⟩ | fr :: rest => stepMode1 tbl cap st.retVal fr rest
  | _ => st

/-- Initial machine state for input `x` under cap `cap`. -/
def initEvalState (cap x : ℕ) : EvalState :=
  if x ≤ cap ∧ 1 ≤ cap then ⟨0, 0, [(0, x, 0, 0)]⟩ else failState

/-- Run `stepEval tbl cap` for `cap` steps from `initEvalState cap x`. -/
def runCode (tbl : List ℕ) (cap x : ℕ) : Option ℕ :=
  let fin := (stepEval tbl cap)^[cap] (initEvalState cap x)
  if fin.mode = 2 then some fin.retVal else none

theorem stepEval_mode2 (tbl : List ℕ) (cap v : ℕ) (stk : List EvalFrame) :
    stepEval tbl cap ⟨2, v, stk⟩ = ⟨2, v, stk⟩ := rfl

theorem stepEval_mode0_cons (tbl : List ℕ) (cap rv : ℕ) (fr : EvalFrame) (rest : List EvalFrame) :
    stepEval tbl cap ⟨0, rv, fr :: rest⟩ = stepMode0 tbl cap fr rest := rfl

theorem stepEval_mode1_cons (tbl : List ℕ) (cap rv : ℕ) (fr : EvalFrame) (rest : List EvalFrame) :
    stepEval tbl cap ⟨1, rv, fr :: rest⟩ = stepMode1 tbl cap rv fr rest := rfl

theorem stepEval_mode1_nil (tbl : List ℕ) (cap rv : ℕ) :
    stepEval tbl cap ⟨1, rv, []⟩ = ⟨2, rv, []⟩ := rfl

theorem stepEval_fail (tbl : List ℕ) (cap : ℕ) :
    stepEval tbl cap failState = failState := rfl

theorem iterate_stepEval_mode2 (tbl : List ℕ) (cap k v : ℕ) (stk : List EvalFrame) :
    (stepEval tbl cap)^[k] ⟨2, v, stk⟩ = ⟨2, v, stk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, stepEval_mode2, ih]

theorem iterate_stepEval_fail (tbl : List ℕ) (cap k : ℕ) :
    (stepEval tbl cap)^[k] failState = failState := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, stepEval_fail, ih]

/-! ## Section 3: Invariants, monotonicity, soundness, and completeness -/

/-- Every value inside a frame is bounded by `cap`. -/
def FrameBounded (tbl : List ℕ) (cap : ℕ) (f : EvalFrame) : Prop :=
  3 * f.1 + 2 < tbl.length ∧ f.2.1 ≤ cap ∧ f.2.2.2 ≤ cap

/-- Every frame on the stack and `retVal` are bounded by `cap`, and `stack.length ≤ cap`. -/
def StateBounded (tbl : List ℕ) (cap : ℕ) (st : EvalState) : Prop :=
  st.mode ≤ 3 ∧ st.retVal ≤ cap ∧ st.stack.length ≤ cap ∧
  (st.mode = 0 → st.stack ≠ []) ∧
  ∀ f ∈ st.stack, FrameBounded tbl cap f

/-- Node-pointer well-formedness relative to `tbl`. -/
def TableValid (tbl : List ℕ) : Prop :=
  ∀ idx, 3 * idx + 2 < tbl.length →
    let tag := tbl.getD (3 * idx) 0
    let c1 := tbl.getD (3 * idx + 1) 0
    let c2 := tbl.getD (3 * idx + 2) 0
    (tag = 4 ∨ tag = 5 ∨ tag = 6 → 3 * c1 + 2 < tbl.length ∧ 3 * c2 + 2 < tbl.length) ∧
    (tag = 7 → 3 * c1 + 2 < tbl.length) ∧
    tag ≤ 7

private lemma tableValid_binary_step {pre suf : List ℕ} {base tag : ℕ} {cf cg : Code}
    (htag : tag = 4 ∨ tag = 5 ∨ tag = 6) (hpre : pre.length = 3 * base)
    (ihf : ∀ pre' suf' base', pre'.length = 3 * base' →
      ∀ idx, base' ≤ idx → idx < base' + codeSize cf →
        let tbl := pre' ++ compileAux base' cf ++ suf'
        (tbl.getD (3 * idx) 0 = 4 ∨ tbl.getD (3 * idx) 0 = 5 ∨ tbl.getD (3 * idx) 0 = 6 →
          3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length ∧ 3 * tbl.getD (3 * idx + 2) 0 + 2 < tbl.length) ∧
        (tbl.getD (3 * idx) 0 = 7 → 3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length) ∧
        tbl.getD (3 * idx) 0 ≤ 7)
    (ihg : ∀ pre' suf' base', pre'.length = 3 * base' →
      ∀ idx, base' ≤ idx → idx < base' + codeSize cg →
        let tbl := pre' ++ compileAux base' cg ++ suf'
        (tbl.getD (3 * idx) 0 = 4 ∨ tbl.getD (3 * idx) 0 = 5 ∨ tbl.getD (3 * idx) 0 = 6 →
          3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length ∧ 3 * tbl.getD (3 * idx + 2) 0 + 2 < tbl.length) ∧
        (tbl.getD (3 * idx) 0 = 7 → 3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length) ∧
        tbl.getD (3 * idx) 0 ≤ 7) :
    let mid := [tag, base + 1, base + 1 + codeSize cf] ++
      compileAux (base + 1) cf ++ compileAux (base + 1 + codeSize cf) cg
    let tbl := pre ++ mid ++ suf
    ∀ idx, base ≤ idx → idx < base + (1 + codeSize cf + codeSize cg) →
      (tbl.getD (3 * idx) 0 = 4 ∨ tbl.getD (3 * idx) 0 = 5 ∨ tbl.getD (3 * idx) 0 = 6 →
        3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length ∧ 3 * tbl.getD (3 * idx + 2) 0 + 2 < tbl.length) ∧
      (tbl.getD (3 * idx) 0 = 7 → 3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length) ∧
      tbl.getD (3 * idx) 0 ≤ 7 := by
  intro mid tbl idx hlo hhi
  have hsf := codeSize_pos cf
  have hsg := codeSize_pos cg
  have hlf := compileAux_length (base + 1) cf
  have hlg := compileAux_length (base + 1 + codeSize cf) cg
  by_cases hbase : idx = base
  · subst hbase
    have hmid_len : mid.length = 3 + 3 * codeSize cf + 3 * codeSize cg := by
      simp only [mid, List.length_append, List.length_cons, List.length_nil, hlf, hlg]
    have hhdr : ∀ j < 3, tbl.getD (3 * idx + j) 0 = mid.getD j 0 := by
      intro j hj
      have h0 := getD_append_slice (pre := pre) (mid := mid) (suf := suf) (k := 3 * idx + j)
        (by omega) (by omega)
      rw [h0, hpre, Nat.add_sub_cancel_left]
    have h0 : tbl.getD (3 * idx) 0 = tag := by simpa [mid] using hhdr 0 (by omega)
    have h1 : tbl.getD (3 * idx + 1) 0 = idx + 1 := by simpa [mid] using hhdr 1 (by omega)
    have h2 : tbl.getD (3 * idx + 2) 0 = idx + 1 + codeSize cf := by simpa [mid] using hhdr 2 (by omega)
    have hlen : tbl.length = 3 * idx + 3 + 3 * codeSize cf + 3 * codeSize cg + suf.length := by
      simp only [tbl, List.length_append, hpre, hmid_len]; omega
    rw [h0, h1, h2]
    refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by omega, by omega⟩
  · by_cases hinF : idx < base + 1 + codeSize cf
    · have heq : tbl = (pre ++ [tag, base + 1, base + 1 + codeSize cf]) ++ compileAux (base + 1) cf ++
          (compileAux (base + 1 + codeSize cf) cg ++ suf) := by
        simp only [tbl, mid, List.append_assoc]
      dsimp only [tbl] at *
      rw [heq]
      exact ihf _ _ (base + 1) (by simp [hpre]; omega) idx (by omega) hinF
    · have heq : tbl = (pre ++ [tag, base + 1, base + 1 + codeSize cf] ++ compileAux (base + 1) cf) ++
          compileAux (base + 1 + codeSize cf) cg ++ suf := by
        simp only [tbl, mid, List.append_assoc]
      dsimp only [tbl] at *
      rw [heq]
      exact ihg _ _ (base + 1 + codeSize cf) (by simp [hpre, hlf]; omega) idx (by omega) (by omega)

private lemma codeAt_tableValid_aux (pre suf : List ℕ) (base : ℕ) (c : Code)
    (hpre : pre.length = 3 * base) :
    ∀ idx, base ≤ idx → idx < base + codeSize c →
      let tbl := pre ++ compileAux base c ++ suf
      (tbl.getD (3 * idx) 0 = 4 ∨ tbl.getD (3 * idx) 0 = 5 ∨ tbl.getD (3 * idx) 0 = 6 →
        3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length ∧ 3 * tbl.getD (3 * idx + 2) 0 + 2 < tbl.length) ∧
      (tbl.getD (3 * idx) 0 = 7 → 3 * tbl.getD (3 * idx + 1) 0 + 2 < tbl.length) ∧
      tbl.getD (3 * idx) 0 ≤ 7 := by
  induction c generalizing pre suf base with
  | zero =>
      intro idx hlo hhi; have hidx : idx = base := by simp only [codeSize] at hhi; omega
      subst hidx
      have h0 := getD_append_slice (pre := pre) (mid := [0, 0, 0]) (suf := suf) (k := 3 * idx) (by omega) (by simp [hpre])
      rw [hpre, Nat.sub_self] at h0; dsimp only [compileAux]; rw [h0]; simp
  | succ =>
      intro idx hlo hhi; have hidx : idx = base := by simp only [codeSize] at hhi; omega
      subst hidx
      have h0 := getD_append_slice (pre := pre) (mid := [1, 0, 0]) (suf := suf) (k := 3 * idx) (by omega) (by simp [hpre])
      rw [hpre, Nat.sub_self] at h0; dsimp only [compileAux]; rw [h0]; simp
  | left =>
      intro idx hlo hhi; have hidx : idx = base := by simp only [codeSize] at hhi; omega
      subst hidx
      have h0 := getD_append_slice (pre := pre) (mid := [2, 0, 0]) (suf := suf) (k := 3 * idx) (by omega) (by simp [hpre])
      rw [hpre, Nat.sub_self] at h0; dsimp only [compileAux]; rw [h0]; simp
  | right =>
      intro idx hlo hhi; have hidx : idx = base := by simp only [codeSize] at hhi; omega
      subst hidx
      have h0 := getD_append_slice (pre := pre) (mid := [3, 0, 0]) (suf := suf) (k := 3 * idx) (by omega) (by simp [hpre])
      rw [hpre, Nat.sub_self] at h0; dsimp only [compileAux]; rw [h0]; simp
  | pair cf cg ihf ihg => exact tableValid_binary_step (tag := 4) (Or.inl rfl) hpre ihf ihg
  | comp cf cg ihf ihg => exact tableValid_binary_step (tag := 5) (Or.inr (Or.inl rfl)) hpre ihf ihg
  | prec cf cg ihf ihg => exact tableValid_binary_step (tag := 6) (Or.inr (Or.inr rfl)) hpre ihf ihg
  | rfind' cf ihf =>
      intro idx hlo hhi
      have hsf := codeSize_pos cf
      have hlf := compileAux_length (base + 1) cf
      by_cases hbase : idx = base
      · subst hbase
        have hhdr : ∀ j < 3, (pre ++ compileAux idx (.rfind' cf) ++ suf).getD (3 * idx + j) 0 =
            (compileAux idx (.rfind' cf)).getD j 0 := by
          intro j hj
          have h0 := getD_append_slice (pre := pre) (mid := compileAux idx (.rfind' cf)) (suf := suf)
            (k := 3 * idx + j) (by omega) (by rw [compileAux_length]; simp only [codeSize]; omega)
          rw [h0, hpre, Nat.add_sub_cancel_left]
        have h0 : (pre ++ compileAux idx (.rfind' cf) ++ suf).getD (3 * idx) 0 = 7 := by
          simpa [compileAux] using hhdr 0 (by omega)
        have h1 : (pre ++ compileAux idx (.rfind' cf) ++ suf).getD (3 * idx + 1) 0 = idx + 1 := by
          simpa [compileAux] using hhdr 1 (by omega)
        have hlen : (pre ++ compileAux idx (.rfind' cf) ++ suf).length =
            3 * idx + 3 + 3 * codeSize cf + suf.length := by
          simp only [compileAux, List.length_append, List.length_cons, List.length_nil, hpre, hlf]; omega
        dsimp only; rw [h0, h1]
        exact ⟨fun h => by omega, fun _ => by omega, by omega⟩
      · have heq : pre ++ compileAux base (.rfind' cf) ++ suf =
            (pre ++ [7, base + 1, 0]) ++ compileAux (base + 1) cf ++ suf := by
          simp only [compileAux, List.append_assoc]
        dsimp only; change (let tbl := pre ++ compileAux base (.rfind' cf) ++ suf; _)
        rw [heq]
        exact ihf (pre ++ [7, base + 1, 0]) suf (base + 1) (by simp [hpre]; omega) idx (by omega)
          (by simp only [codeSize] at hhi; omega)

theorem tableValid_compileCode (c : Code) : TableValid (compileCode c) := by
  intro idx hlt
  have hlen := compileCode_length c
  have h := codeAt_tableValid_aux [] [] 0 c rfl idx (Nat.zero_le _) (by omega)
  simpa [compileCode] using h

private lemma failState_bounded (tbl : List ℕ) (cap : ℕ) : StateBounded tbl cap failState :=
  ⟨by decide, Nat.zero_le _, Nat.zero_le _, fun h => by simp [failState] at h,
    fun _ h => by simp [failState] at h⟩

theorem stepEval_bounded {tbl : List ℕ} {cap : ℕ} (htbl : TableValid tbl) {st : EvalState}
    (hb : StateBounded tbl cap st) : StateBounded tbl cap (stepEval tbl cap st) := by
  obtain ⟨hm, hret, hlen, hne0, hfr⟩ := hb
  have hfail := failState_bounded tbl cap
  cases hmd : st.mode with
  | zero =>
      cases hstk : st.stack with
      | nil => rw [stepEval, hmd, hstk]; exact hfail
      | cons fr rest =>
          rcases fr with ⟨node, arg, phase, saved⟩
          have hfr0 := hfr (node, arg, phase, saved) (by rw [hstk]; simp)
          have hfrRest : ∀ f ∈ rest, FrameBounded tbl cap f := fun f hf => hfr f (by rw [hstk]; simp [hf])
          have htv := htbl node hfr0.1
          have hlen_rest : rest.length < cap := by rw [hstk] at hlen; simp at hlen; omega
          simp only [stepEval, hmd, hstk, stepMode0]
          split
          · dsimp only [StateBounded]
            exact ⟨by omega, Nat.zero_le _, Nat.le_of_lt hlen_rest, fun h => by omega, hfrRest⟩
          · split_ifs with h1
            · dsimp only [StateBounded]
              exact ⟨by omega, h1, Nat.le_of_lt hlen_rest, fun h => by omega, hfrRest⟩
            · exact hfail
          · dsimp only [StateBounded]
            exact ⟨by omega, le_trans (Nat.unpair_left_le arg) hfr0.2.1, Nat.le_of_lt hlen_rest,
              fun h => by omega, hfrRest⟩
          · dsimp only [StateBounded]
            exact ⟨by omega, le_trans (Nat.unpair_right_le arg) hfr0.2.1, Nat.le_of_lt hlen_rest,
              fun h => by omega, hfrRest⟩
          · rename_i htag
            split_ifs with hsp
            · dsimp only [StateBounded]
              refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
              intro f hf; simp only [List.mem_cons] at hf
              rcases hf with rfl | rfl | hf
              · exact ⟨(htv.1 (Or.inl htag)).1, hfr0.2.1, Nat.zero_le _⟩
              · exact ⟨hfr0.1, hfr0.2.1, Nat.zero_le _⟩
              · exact hfrRest f hf
            · exact hfail
          · rename_i htag
            split_ifs with hsp
            · dsimp only [StateBounded]
              refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
              intro f hf; simp only [List.mem_cons] at hf
              rcases hf with rfl | rfl | hf
              · exact ⟨(htv.1 (Or.inr (Or.inl htag))).2, hfr0.2.1, Nat.zero_le _⟩
              · exact ⟨hfr0.1, hfr0.2.1, Nat.zero_le _⟩
              · exact hfrRest f hf
            · exact hfail
          · rename_i htag
            split_ifs with hp0 hsp
            · dsimp only [StateBounded]
              refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
              intro f hf; simp only [List.mem_cons] at hf
              rcases hf with rfl | hf
              · exact ⟨(htv.1 (Or.inr (Or.inr htag))).1, le_trans (Nat.unpair_left_le arg) hfr0.2.1, Nat.zero_le _⟩
              · exact hfrRest f hf
            · dsimp only [StateBounded]
              refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
              intro f hf; simp only [List.mem_cons] at hf
              rcases hf with rfl | rfl | hf
              · exact ⟨hfr0.1, hsp.2, Nat.zero_le _⟩
              · exact ⟨hfr0.1, hfr0.2.1, Nat.zero_le _⟩
              · exact hfrRest f hf
            · exact hfail
          · rename_i hne0 hne1 hne2 hne3 hne4 hne5 hne6
            have ht7 : tbl.getD (3 * node) 0 = 7 := by
              have hle7 := htv.2.2
              have h0 : tbl.getD (3 * node) 0 ≠ 0 := hne0
              have h1 : tbl.getD (3 * node) 0 ≠ 1 := hne1
              have h2 : tbl.getD (3 * node) 0 ≠ 2 := hne2
              have h3 : tbl.getD (3 * node) 0 ≠ 3 := hne3
              have h4 : tbl.getD (3 * node) 0 ≠ 4 := hne4
              have h5 : tbl.getD (3 * node) 0 ≠ 5 := hne5
              have h6 : tbl.getD (3 * node) 0 ≠ 6 := hne6
              omega
            split_ifs with hsp
            · dsimp only [StateBounded]
              refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
              intro f hf; simp only [List.mem_cons] at hf
              rcases hf with rfl | rfl | hf
              · exact ⟨htv.2.1 ht7, hfr0.2.1, Nat.zero_le _⟩
              · exact ⟨hfr0.1, hfr0.2.1, Nat.zero_le _⟩
              · exact hfrRest f hf
            · exact hfail
  | succ m' =>
      cases m' with
      | zero =>
          cases hstk : st.stack with
          | nil =>
              simp only [stepEval, hmd, hstk]
              dsimp only [StateBounded]
              exact ⟨by omega, hret, Nat.zero_le _, fun h => by omega, fun _ h => by simp at h⟩
          | cons fr rest =>
              rcases fr with ⟨node, arg, phase, saved⟩
              have hfr0 := hfr (node, arg, phase, saved) (by rw [hstk]; simp)
              have hfrRest : ∀ f ∈ rest, FrameBounded tbl cap f := fun f hf => hfr f (by rw [hstk]; simp [hf])
              have htv := htbl node hfr0.1
              have hlen_rest : rest.length < cap := by rw [hstk] at hlen; simp at hlen; omega
              simp only [stepEval, hmd, hstk, stepMode1]
              split
              · rename_i htag
                split_ifs with hph1 hsp hr4
                · dsimp only [StateBounded]
                  refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
                  intro f hf; simp only [List.mem_cons] at hf
                  rcases hf with rfl | rfl | hf
                  · exact ⟨(htv.1 (Or.inl htag)).2, hfr0.2.1, Nat.zero_le _⟩
                  · exact ⟨hfr0.1, hfr0.2.1, hret⟩
                  · exact hfrRest f hf
                · exact hfail
                · dsimp only [StateBounded]
                  exact ⟨by omega, hr4, Nat.le_of_lt hlen_rest, fun h => by omega, hfrRest⟩
                · exact hfail
              · rename_i htag
                dsimp only [StateBounded]
                refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
                intro f hf; simp only [List.mem_cons] at hf
                rcases hf with rfl | hf
                · exact ⟨(htv.1 (Or.inr (Or.inl htag))).1, hret, Nat.zero_le _⟩
                · exact hfrRest f hf
              · rename_i htag
                split_ifs with hp6
                · dsimp only [StateBounded]
                  refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
                  intro f hf; simp only [List.mem_cons] at hf
                  rcases hf with rfl | hf
                  · exact ⟨(htv.1 (Or.inr (Or.inr htag))).2, hp6.2, Nat.zero_le _⟩
                  · exact hfrRest f hf
                · exact hfail
              · split_ifs with hv0 hp7
                · dsimp only [StateBounded]
                  exact ⟨by omega, le_trans (Nat.unpair_right_le arg) hfr0.2.1, Nat.le_of_lt hlen_rest,
                    fun h => by omega, hfrRest⟩
                · dsimp only [StateBounded]
                  refine ⟨by omega, Nat.zero_le _, by simp; omega, fun _ => List.cons_ne_nil _ _, ?_⟩
                  intro f hf; simp only [List.mem_cons] at hf
                  rcases hf with rfl | hf
                  · exact ⟨hfr0.1, hp7.2, Nat.zero_le _⟩
                  · exact hfrRest f hf
                · exact hfail
      | succ _ => simp only [stepEval, hmd]; exact ⟨hm, hret, hlen, hne0, hfr⟩

theorem iterate_stepEval_bounded {tbl : List ℕ} {cap : ℕ} (htbl : TableValid tbl) {st : EvalState}
    (hb : StateBounded tbl cap st) (k : ℕ) :
    StateBounded tbl cap ((stepEval tbl cap)^[k] st) := by
  induction k generalizing st with
  | zero => exact hb
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (stepEval_bounded htbl hb)

/-- If a step under `cap₁` does not fail (`mode ≠ 3`), the exact same step occurs under any `cap₂ ≥ cap₁`. -/
theorem stepEval_mono {tbl : List ℕ} {cap₁ cap₂ : ℕ} (hcap : cap₁ ≤ cap₂) {st : EvalState}
    (hgood : (stepEval tbl cap₁ st).mode ≠ 3) :
    stepEval tbl cap₂ st = stepEval tbl cap₁ st := by
  cases hmd : st.mode with
  | zero =>
      cases hstk : st.stack with
      | nil => simp only [stepEval, hmd, hstk, failState] at hgood; exact absurd rfl hgood
      | cons fr rest =>
          simp only [stepEval, hmd, hstk, stepMode0] at hgood ⊢
          generalize tbl.getD (3 * fr.1) 0 = tag at hgood ⊢
          by_cases h0 : tag = 0; · subst h0; rfl
          by_cases h1 : tag = 1; · subst h1; simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
          by_cases h2 : tag = 2; · subst h2; rfl
          by_cases h3 : tag = 3; · subst h3; rfl
          by_cases h4 : tag = 4; · subst h4; simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
          by_cases h5 : tag = 5; · subst h5; simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
          by_cases h6 : tag = 6; · subst h6; simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
          obtain ⟨k, rfl⟩ : ∃ k, tag = k + 7 := ⟨tag - 7, by omega⟩
          simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
  | succ m' =>
      cases m' with
      | zero =>
          cases hstk : st.stack with
          | nil => simp only [stepEval, hmd, hstk]
          | cons fr rest =>
              simp only [stepEval, hmd, hstk, stepMode1] at hgood ⊢
              generalize tbl.getD (3 * fr.1) 0 = tag at hgood ⊢
              by_cases h4 : tag = 4; · subst h4; simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
              by_cases h5 : tag = 5; · subst h5; rfl
              by_cases h6 : tag = 6; · subst h6; simp only at hgood ⊢; split_ifs at hgood ⊢ <;> first | rfl | (exfalso; omega) | (simp [failState] at hgood)
              split at hgood <;> try omega
              split <;> try (first | omega | rfl)
              by_cases hp1 : (Nat.unpair fr.2.1).2 + 1 ≤ cap₁ ∧
                  Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) ≤ cap₁
              · have hp2 : (Nat.unpair fr.2.1).2 + 1 ≤ cap₂ ∧
                    Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) ≤ cap₂ := by omega
                simp [hp1, hp2]
              · split_ifs at hgood; simp_all [failState]
      | succ _ => simp only [stepEval, hmd]

theorem runCode_mono {tbl : List ℕ} {cap₁ cap₂ x v : ℕ} (hcap : cap₁ ≤ cap₂)
    (h : runCode tbl cap₁ x = some v) : runCode tbl cap₂ x = some v := by
  unfold runCode at h ⊢; dsimp only at h ⊢
  split_ifs at h with hm
  · cases h
    have hxc : x ≤ cap₁ ∧ 1 ≤ cap₁ := by
      by_contra hnot
      have hinit : initEvalState cap₁ x = failState := by simp [initEvalState, hnot]
      rw [hinit, iterate_stepEval_fail] at hm; simp [failState] at hm
    have hinit_eq : initEvalState cap₂ x = initEvalState cap₁ x := by
      simp only [initEvalState, hxc, true_and, ↓reduceIte, show x ≤ cap₂ ∧ 1 ≤ cap₂ by omega]
    have hno_fail : ∀ j ≤ cap₁, ((stepEval tbl cap₁)^[j] (initEvalState cap₁ x)).mode ≠ 3 := by
      intro j hj h3
      have hmode3_abs : ∀ k (s : EvalState), s.mode = 3 → ((stepEval tbl cap₁)^[k] s).mode = 3 := by
        intro k; induction k with
        | zero => intro s hs; exact hs
        | succ k ih =>
            intro s hs; rw [Function.iterate_succ_apply]
            have hstep : stepEval tbl cap₁ s = s := by unfold stepEval; rw [hs]; rfl
            rw [hstep]; exact ih s hs
      have hfin := hmode3_abs (cap₁ - j) ((stepEval tbl cap₁)^[j] (initEvalState cap₁ x)) h3
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at hfin; omega
    have hagree : ∀ j ≤ cap₁,
        (stepEval tbl cap₂)^[j] (initEvalState cap₂ x) =
        (stepEval tbl cap₁)^[j] (initEvalState cap₁ x) := by
      intro j; induction j with
      | zero => intro _; exact hinit_eq
      | succ j ih =>
          intro hj
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          exact stepEval_mono hcap (by simpa [Function.iterate_succ_apply'] using hno_fail (j + 1) hj)
    have hcap1 := hagree cap₁ le_rfl
    have hfin2 : (stepEval tbl cap₂)^[cap₂] (initEvalState cap₂ x) =
        (stepEval tbl cap₁)^[cap₁] (initEvalState cap₁ x) := by
      have hsub : (stepEval tbl cap₂)^[(cap₂ - cap₁) + cap₁] (initEvalState cap₂ x) =
          (stepEval tbl cap₁)^[cap₁] (initEvalState cap₁ x) := by
        rw [Function.iterate_add_apply, hcap1]
        rcases hst : (stepEval tbl cap₁)^[cap₁] (initEvalState cap₁ x) with ⟨md, rv, stk⟩
        rw [hst] at hm; dsimp only at hm; subst hm
        exact iterate_stepEval_mode2 tbl cap₂ (cap₂ - cap₁) rv stk
      rwa [Nat.sub_add_cancel hcap] at hsub
    rw [hfin2, hm]; simp

private lemma first_return_step {tbl : List ℕ} {cap : ℕ} :
    ∀ (m : ℕ) (s₀ : EvalState) (d : ℕ),
      d < s₀.stack.length →
      ((stepEval tbl cap)^[m] s₀).stack.length ≤ d →
      ∃ t ≤ m,
        ((stepEval tbl cap)^[t] s₀).stack.length ≤ d ∧
        ∀ j < t, d < ((stepEval tbl cap)^[j] s₀).stack.length := by
  intro m; induction m with
  | zero => intro s₀ d h1 h2; simp at h2; omega
  | succ m' ihm =>
      intro s₀ d h1 h2
      by_cases h1' : (stepEval tbl cap s₀).stack.length ≤ d
      · refine ⟨1, by omega, by simpa using h1', fun j hj => ?_⟩
        have : j = 0 := by omega
        subst this; exact h1
      · rw [Function.iterate_succ_apply] at h2
        obtain ⟨t, ht, hle, hlt⟩ := ihm (stepEval tbl cap s₀) d (by omega) h2
        refine ⟨t + 1, by omega, by rwa [Function.iterate_succ_apply], fun j hj => ?_⟩
        cases j with
        | zero => exact h1
        | succ j' => rw [Function.iterate_succ_apply]; exact hlt j' (by omega)

private lemma stepMode0_suffix {tbl : List ℕ} {cap : ℕ} {top : EvalFrame} {pref' suf : List EvalFrame} :
    let s1 := stepMode0 tbl cap top (pref' ++ suf)
    s1 = failState ∨
    (s1.mode = 1 ∧ s1.stack = pref' ++ suf) ∨
    (s1.mode = 0 ∧ ∃ p, p ≠ [] ∧ s1.stack = p ++ suf) := by
  dsimp only [stepMode0]
  split
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · split_ifs
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · split_ifs
    · exact Or.inr (Or.inr ⟨rfl, _ :: _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl
  · split_ifs
    · exact Or.inr (Or.inr ⟨rfl, _ :: _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl
  · split_ifs
    · exact Or.inr (Or.inr ⟨rfl, _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, _ :: _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl
  · split_ifs
    · exact Or.inr (Or.inr ⟨rfl, _ :: _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl

private lemma stepMode1_suffix {tbl : List ℕ} {cap v : ℕ} {top : EvalFrame} {pref' suf : List EvalFrame} :
    let s1 := stepMode1 tbl cap v top (pref' ++ suf)
    s1 = failState ∨
    (s1.mode = 1 ∧ s1.stack = pref' ++ suf) ∨
    (s1.mode = 0 ∧ ∃ p, p ≠ [] ∧ s1.stack = p ++ suf) := by
  dsimp only [stepMode1]
  split
  · split_ifs
    · exact Or.inr (Or.inr ⟨rfl, _ :: _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, _ :: pref', List.cons_ne_nil _ _, rfl⟩)
  · split_ifs
    · exact Or.inr (Or.inr ⟨rfl, _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl
  · split_ifs
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, _ :: pref', List.cons_ne_nil _ _, rfl⟩)
    · exact Or.inl rfl

private lemma first_hit_suffix {tbl : List ℕ} {cap : ℕ} :
    ∀ (j : ℕ) (s : EvalState) (suf : List EvalFrame),
      (∃ pref, pref ≠ [] ∧ s.stack = pref ++ suf) → s.mode ≤ 1 →
      ((stepEval tbl cap)^[j] s).stack.length ≤ suf.length →
      (∀ i < j, suf.length < ((stepEval tbl cap)^[i] s).stack.length) →
      (stepEval tbl cap)^[j] s = failState ∨ ∃ w, (stepEval tbl cap)^[j] s = ⟨1, w, suf⟩ := by
  intro j; induction j with
  | zero =>
      intro s suf ⟨pref, hne, hstk⟩ _ hle _
      simp only [Function.iterate_zero_apply, hstk, List.length_append] at hle
      have : 0 < pref.length := List.length_pos_iff.mpr hne
      omega
  | succ j' ihj =>
      intro s suf ⟨pref, hne, hstk⟩ hmd hle hlt
      rcases List.exists_cons_of_ne_nil hne with ⟨top, pref', rfl⟩
      have hstk' : s.stack = top :: (pref' ++ suf) := by simpa using hstk
      have hstep_cls :
          stepEval tbl cap s = failState ∨
          ((stepEval tbl cap s).mode = 1 ∧ (stepEval tbl cap s).stack = pref' ++ suf) ∨
          ((stepEval tbl cap s).mode = 0 ∧ ∃ p, p ≠ [] ∧ (stepEval tbl cap s).stack = p ++ suf) := by
        unfold stepEval
        cases h0 : s.mode with
        | zero => rw [hstk']; exact stepMode0_suffix
        | succ m' =>
            have hm' : m' = 0 := by omega
            subst hm'; rw [hstk']; exact stepMode1_suffix
      rw [Function.iterate_succ_apply] at hle ⊢
      cases j' with
      | zero =>
          simp only [Function.iterate_zero_apply] at hle ⊢
          rcases hstep_cls with hfail | ⟨hm1, hst1⟩ | ⟨_, p, hp, hst1⟩
          · exact Or.inl hfail
          · rw [hst1, List.length_append] at hle
            have hp0 : pref' = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hp0; simp only [List.nil_append] at hst1
            rcases h : stepEval tbl cap s with ⟨md, rv, stk⟩
            rw [h] at hm1 hst1; dsimp only at hm1 hst1; subst hm1 hst1
            exact Or.inr ⟨rv, rfl⟩
          · rw [hst1, List.length_append] at hle
            have : 0 < p.length := List.length_pos_iff.mpr hp
            omega
      | succ j'' =>
          have hgt1 : suf.length < (stepEval tbl cap s).stack.length := by
            have := hlt 1 (by omega); simpa using this
          have hlt' : ∀ i < j'' + 1, suf.length < ((stepEval tbl cap)^[i] (stepEval tbl cap s)).stack.length := by
            intro i hi; have := hlt (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this
          rcases hstep_cls with hfail | ⟨hm1, hst1⟩ | ⟨hm0, p, hp, hst1⟩
          · rw [hfail, iterate_stepEval_fail]; exact Or.inl rfl
          · have hpne : pref' ≠ [] := by
              intro hnil; rw [hnil, List.nil_append] at hst1; rw [hst1] at hgt1; omega
            exact ihj (stepEval tbl cap s) suf ⟨pref', hpne, hst1⟩ (by omega) hle hlt'
          · exact ihj (stepEval tbl cap s) suf ⟨p, hp, hst1⟩ (by omega) hle hlt'

private lemma eval_sound_aux {tbl : List ℕ} {cap : ℕ} :
    ∀ (k : ℕ) (node arg v : ℕ) (c : Code) (rest : List EvalFrame),
      CodeAt tbl node c →
      (stepEval tbl cap)^[k] ⟨0, 0, (node, arg, 0, 0) :: rest⟩ = ⟨1, v, rest⟩ →
      (∀ j < k, rest.length < ((stepEval tbl cap)^[j] ⟨0, 0, (node, arg, 0, 0) :: rest⟩).stack.length) →
      v ∈ c.eval arg := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro node arg v c rest hAt hrun hstrict
    cases k with
    | zero => simp at hrun
    | succ k' =>
      rw [Function.iterate_succ_apply] at hrun
      have hstrict' : ∀ j < k', rest.length <
          ((stepEval tbl cap)^[j] (stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩)).stack.length := by
        intro j hj; have := hstrict (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this
      cases c with
      | zero =>
          obtain ⟨_, htag⟩ := hAt
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ = ⟨1, 0, rest⟩ := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun
          cases k' with
          | zero => cases hrun; exact Part.mem_some 0
          | succ _ => have := hstrict' 0 (by omega); simp [hst] at this
      | succ =>
          obtain ⟨_, htag⟩ := hAt
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ =
              if arg + 1 ≤ cap then ⟨1, arg + 1, rest⟩ else failState := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun
          split_ifs at hrun with hle
          · cases k' with
            | zero => cases hrun; exact Part.mem_some _
            | succ _ => have := hstrict' 0 (by omega); simp [hst, hle] at this
          · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
      | left =>
          obtain ⟨_, htag⟩ := hAt
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ = ⟨1, (Nat.unpair arg).1, rest⟩ := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun
          cases k' with
          | zero => cases hrun; exact Part.mem_some _
          | succ _ => have := hstrict' 0 (by omega); simp [hst] at this
      | right =>
          obtain ⟨_, htag⟩ := hAt
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ = ⟨1, (Nat.unpair arg).2, rest⟩ := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun
          cases k' with
          | zero => cases hrun; exact Part.mem_some _
          | succ _ => have := hstrict' 0 (by omega); simp [hst] at this
      | pair cf cg =>
          obtain ⟨_, htag, hAtf, hAtg⟩ := hAt
          set c1 := tbl.getD (3 * node + 1) 0
          set c2 := tbl.getD (3 * node + 2) 0
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ =
              if rest.length + 2 ≤ cap then ⟨0, 0, (c1, arg, 0, 0) :: (node, arg, 1, 0) :: rest⟩
              else failState := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun hstrict'
          split_ifs at hrun hstrict' with hsp
          · let suf1 := (node, arg, 1, 0) :: rest
            obtain ⟨t1, ht1_le, ht1_hit, ht1_gt⟩ := first_return_step k' ⟨0, 0, (c1, arg, 0, 0) :: suf1⟩ suf1.length
              (by simp [suf1]) (by rw [hrun]; simp [suf1])
            rcases first_hit_suffix t1 ⟨0, 0, (c1, arg, 0, 0) :: suf1⟩ suf1
                ⟨[(c1, arg, 0, 0)], List.cons_ne_nil _ _, rfl⟩ (Nat.zero_le 1) ht1_hit ht1_gt with hfail1 | ⟨v1, hv1⟩
            · rw [show k' = (k' - t1) + t1 by omega, Function.iterate_add_apply, hfail1,
                iterate_stepEval_fail] at hrun; simp [failState] at hrun
            · have hv1_eval : v1 ∈ cf.eval arg := ih t1 (by omega) c1 arg v1 cf suf1 hAtf hv1 ht1_gt
              have hk'_gt : t1 < k' := by
                by_contra hge; have heq : t1 = k' := by omega
                subst heq; rw [hv1] at hrun; simp [suf1] at hrun
              obtain ⟨m1, hm1⟩ : ∃ m1, k' = (m1 + 1) + t1 := ⟨k' - t1 - 1, by omega⟩
              rw [hm1, Function.iterate_add_apply, hv1, Function.iterate_succ_apply] at hrun
              have hst1 : stepEval tbl cap ⟨1, v1, suf1⟩ =
                  if rest.length + 2 ≤ cap then ⟨0, 0, (c2, arg, 0, 0) :: (node, arg, 2, v1) :: rest⟩
                  else failState := by
                rw [stepEval_mode1_cons]; dsimp only [stepMode1, suf1]; rw [htag]; simp [c2]
              rw [hst1, ite_eq_left hsp] at hrun
              let suf2 := (node, arg, 2, v1) :: rest
              obtain ⟨t2, ht2_le, ht2_hit, ht2_gt⟩ := first_return_step m1 ⟨0, 0, (c2, arg, 0, 0) :: suf2⟩ suf2.length
                (by simp [suf2]) (by rw [hrun]; simp [suf2])
              rcases first_hit_suffix t2 ⟨0, 0, (c2, arg, 0, 0) :: suf2⟩ suf2
                  ⟨[(c2, arg, 0, 0)], List.cons_ne_nil _ _, rfl⟩ (Nat.zero_le 1) ht2_hit ht2_gt with hfail2 | ⟨v2, hv2⟩
              · rw [show m1 = (m1 - t2) + t2 by omega, Function.iterate_add_apply, hfail2,
                  iterate_stepEval_fail] at hrun; simp [failState] at hrun
              · have hv2_eval : v2 ∈ cg.eval arg := ih t2 (by omega) c2 arg v2 cg suf2 hAtg hv2 ht2_gt
                have hm1_gt : t2 < m1 := by
                  by_contra hge; have heq : t2 = m1 := by omega
                  subst heq; rw [hv2] at hrun; simp [suf2] at hrun
                obtain ⟨m2, hm2⟩ : ∃ m2, m1 = (m2 + 1) + t2 := ⟨m1 - t2 - 1, by omega⟩
                rw [hm2, Function.iterate_add_apply, hv2, Function.iterate_succ_apply] at hrun
                have hst2 : stepEval tbl cap ⟨1, v2, suf2⟩ =
                    if Nat.pair v1 v2 ≤ cap then ⟨1, Nat.pair v1 v2, rest⟩ else failState := by
                  rw [stepEval_mode1_cons]; dsimp only [stepMode1, suf2]; rw [htag]; simp
                rw [hst2] at hrun
                split_ifs at hrun with hrle
                · cases m2 with
                  | zero =>
                      cases hrun
                      simp only [Code.eval, Seq.seq, Functor.map, Part.mem_bind_iff, Part.mem_map_iff]
                      exact ⟨Nat.pair v1, ⟨v1, hv1_eval, rfl⟩, v2, hv2_eval, rfl⟩
                  | succ _ =>
                      have hbig := hstrict' (t1 + 1 + t2 + 1) (by omega)
                      rw [show t1 + 1 + t2 + 1 = (1 + t2) + (1 + t1) by omega,
                        Function.iterate_add_apply,
                        show 1 + t1 = t1 + 1 by omega, Function.iterate_succ_apply', hv1, hst1, ite_eq_left hsp,
                        show 1 + t2 = t2 + 1 by omega, Function.iterate_succ_apply', hv2, hst2, ite_eq_left hrle] at hbig
                      simp at hbig
                · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
          · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
      | comp cf cg =>
          obtain ⟨_, htag, hAtf, hAtg⟩ := hAt
          set c1 := tbl.getD (3 * node + 1) 0
          set c2 := tbl.getD (3 * node + 2) 0
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ =
              if rest.length + 2 ≤ cap then ⟨0, 0, (c2, arg, 0, 0) :: (node, arg, 1, 0) :: rest⟩
              else failState := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun hstrict'
          split_ifs at hrun hstrict' with hsp
          · let suf1 := (node, arg, 1, 0) :: rest
            obtain ⟨t1, ht1_le, ht1_hit, ht1_gt⟩ := first_return_step k' ⟨0, 0, (c2, arg, 0, 0) :: suf1⟩ suf1.length
              (by simp [suf1]) (by rw [hrun]; simp [suf1])
            rcases first_hit_suffix t1 ⟨0, 0, (c2, arg, 0, 0) :: suf1⟩ suf1
                ⟨[(c2, arg, 0, 0)], List.cons_ne_nil _ _, rfl⟩ (Nat.zero_le 1) ht1_hit ht1_gt with hfail1 | ⟨v1, hv1⟩
            · rw [show k' = (k' - t1) + t1 by omega, Function.iterate_add_apply, hfail1,
                iterate_stepEval_fail] at hrun; simp [failState] at hrun
            · have hv1_eval : v1 ∈ cg.eval arg := ih t1 (by omega) c2 arg v1 cg suf1 hAtg hv1 ht1_gt
              have hk'_gt : t1 < k' := by
                by_contra hge; have heq : t1 = k' := by omega
                subst heq; rw [hv1] at hrun; simp [suf1] at hrun
              obtain ⟨m1, hm1⟩ : ∃ m1, k' = (m1 + 1) + t1 := ⟨k' - t1 - 1, by omega⟩
              rw [hm1, Function.iterate_add_apply, hv1, Function.iterate_succ_apply] at hrun
              have hst1 : stepEval tbl cap ⟨1, v1, suf1⟩ = ⟨0, 0, (c1, v1, 0, 0) :: rest⟩ := by
                rw [stepEval_mode1_cons]; dsimp only [stepMode1, suf1]; rw [htag]; rfl
              rw [hst1] at hrun
              have hstrict_m1 : ∀ j < m1, rest.length <
                  ((stepEval tbl cap)^[j] ⟨0, 0, (c1, v1, 0, 0) :: rest⟩).stack.length := by
                intro j hj
                have := hstrict' (j + 1 + t1) (by omega)
                rw [Function.iterate_add_apply, hv1, Function.iterate_succ_apply, hst1] at this
                exact this
              have hv_eval : v ∈ cf.eval v1 := ih m1 (by omega) c1 v1 v cf rest hAtf hrun hstrict_m1
              change v ∈ Part.bind (cg.eval arg) cf.eval
              exact Part.mem_bind_iff.mpr ⟨v1, hv1_eval, hv_eval⟩
          · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
      | prec cf cg =>
          obtain ⟨hnode, htag, hAtf, hAtg⟩ := hAt
          set c1 := tbl.getD (3 * node + 1) 0
          set c2 := tbl.getD (3 * node + 2) 0
          rcases hp_eq : Nat.unpair arg with ⟨a, n⟩
          have harg_eq : arg = Nat.pair a n := (Nat.pair_eq_of_unpair_eq hp_eq).symm
          cases n with
          | zero =>
              have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ =
                  ⟨0, 0, (c1, a, 0, 0) :: rest⟩ := by
                rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag, hp_eq]; simp [c1]
              rw [hst] at hrun hstrict'
              have hv_eval : v ∈ cf.eval a := ih k' (by omega) c1 a v cf rest hAtf hrun hstrict'
              rw [harg_eq, Code.eval_prec_zero]; exact hv_eval
          | succ y =>
              have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ =
                  if rest.length + 2 ≤ cap ∧ Nat.pair a y ≤ cap then
                    ⟨0, 0, (node, Nat.pair a y, 0, 0) :: (node, arg, 1, 0) :: rest⟩
                  else failState := by
                rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag, hp_eq]; simp
              rw [hst] at hrun hstrict'
              split_ifs at hrun hstrict' with hsp
              · let suf1 := (node, arg, 1, 0) :: rest
                obtain ⟨t1, ht1_le, ht1_hit, ht1_gt⟩ := first_return_step k' ⟨0, 0, (node, Nat.pair a y, 0, 0) :: suf1⟩ suf1.length
                  (by simp [suf1]) (by rw [hrun]; simp [suf1])
                rcases first_hit_suffix t1 ⟨0, 0, (node, Nat.pair a y, 0, 0) :: suf1⟩ suf1
                    ⟨[(node, Nat.pair a y, 0, 0)], List.cons_ne_nil _ _, rfl⟩ (Nat.zero_le 1) ht1_hit ht1_gt with hfail1 | ⟨v1, hv1⟩
                · rw [show k' = (k' - t1) + t1 by omega, Function.iterate_add_apply, hfail1,
                    iterate_stepEval_fail] at hrun; simp [failState] at hrun
                · have hAt_prec : CodeAt tbl node (.prec cf cg) := ⟨hnode, htag, hAtf, hAtg⟩
                  have hv1_eval : v1 ∈ (Code.prec cf cg).eval (Nat.pair a y) :=
                    ih t1 (by omega) node (Nat.pair a y) v1 (.prec cf cg) suf1 hAt_prec hv1 ht1_gt
                  have hk'_gt : t1 < k' := by
                    by_contra hge; have heq : t1 = k' := by omega
                    subst heq; rw [hv1] at hrun; simp [suf1] at hrun
                  obtain ⟨m1, hm1⟩ : ∃ m1, k' = (m1 + 1) + t1 := ⟨k' - t1 - 1, by omega⟩
                  rw [hm1, Function.iterate_add_apply, hv1, Function.iterate_succ_apply] at hrun
                  have hst1 : stepEval tbl cap ⟨1, v1, suf1⟩ =
                      if Nat.pair y v1 ≤ cap ∧ Nat.pair a (Nat.pair y v1) ≤ cap then
                        ⟨0, 0, (c2, Nat.pair a (Nat.pair y v1), 0, 0) :: rest⟩
                      else failState := by
                    rw [stepEval_mode1_cons]; dsimp only [stepMode1, suf1]; rw [htag, hp_eq]; simp [c2]
                  rw [hst1] at hrun
                  split_ifs at hrun with hp2
                  · have hstrict_m1 : ∀ j < m1, rest.length <
                        ((stepEval tbl cap)^[j] ⟨0, 0, (c2, Nat.pair a (Nat.pair y v1), 0, 0) :: rest⟩).stack.length := by
                      intro j hj
                      have := hstrict' (j + 1 + t1) (by omega)
                      rw [Function.iterate_add_apply, hv1, Function.iterate_succ_apply, hst1, ite_eq_left hp2] at this
                      exact this
                    have hv_eval : v ∈ cg.eval (Nat.pair a (Nat.pair y v1)) :=
                      ih m1 (by omega) c2 (Nat.pair a (Nat.pair y v1)) v cg rest hAtg hrun hstrict_m1
                    rw [harg_eq, Code.eval_prec_succ]
                    exact Part.mem_bind_iff.mpr ⟨v1, hv1_eval, hv_eval⟩
                  · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
              · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
      | rfind' cf =>
          obtain ⟨hnode, htag, hAtf⟩ := hAt
          set c1 := tbl.getD (3 * node + 1) 0
          have hst : stepEval tbl cap ⟨0, 0, (node, arg, 0, 0) :: rest⟩ =
              if rest.length + 2 ≤ cap then ⟨0, 0, (c1, arg, 0, 0) :: (node, arg, 1, 0) :: rest⟩
              else failState := by
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag]; rfl
          rw [hst] at hrun hstrict'
          split_ifs at hrun hstrict' with hsp
          · let suf1 := (node, arg, 1, 0) :: rest
            obtain ⟨t1, ht1_le, ht1_hit, ht1_gt⟩ := first_return_step k' ⟨0, 0, (c1, arg, 0, 0) :: suf1⟩ suf1.length
              (by simp [suf1]) (by rw [hrun]; simp [suf1])
            rcases first_hit_suffix t1 ⟨0, 0, (c1, arg, 0, 0) :: suf1⟩ suf1
                ⟨[(c1, arg, 0, 0)], List.cons_ne_nil _ _, rfl⟩ (Nat.zero_le 1) ht1_hit ht1_gt with hfail1 | ⟨v1, hv1⟩
            · rw [show k' = (k' - t1) + t1 by omega, Function.iterate_add_apply, hfail1,
                iterate_stepEval_fail] at hrun; simp [failState] at hrun
            · have hv1_eval : v1 ∈ cf.eval arg := ih t1 (by omega) c1 arg v1 cf suf1 hAtf hv1 ht1_gt
              have hk'_gt : t1 < k' := by
                by_contra hge; have heq : t1 = k' := by omega
                subst heq; rw [hv1] at hrun; simp [suf1] at hrun
              obtain ⟨m1, hm1⟩ : ∃ m1, k' = (m1 + 1) + t1 := ⟨k' - t1 - 1, by omega⟩
              rw [hm1, Function.iterate_add_apply, hv1, Function.iterate_succ_apply] at hrun
              rcases hp_eq : Nat.unpair arg with ⟨a, m⟩
              have harg_eq : arg = Nat.pair a m := (Nat.pair_eq_of_unpair_eq hp_eq).symm
              have hst1 : stepEval tbl cap ⟨1, v1, suf1⟩ =
                  if v1 = 0 then ⟨1, m, rest⟩
                  else if m + 1 ≤ cap ∧ Nat.pair a (m + 1) ≤ cap then
                    ⟨0, 0, (node, Nat.pair a (m + 1), 0, 0) :: rest⟩
                  else failState := by
                rw [stepEval_mode1_cons]; dsimp only [stepMode1, suf1]; rw [htag, hp_eq]; simp
              rw [hst1] at hrun
              by_cases hv10 : v1 = 0
              · rw [ite_eq_left hv10] at hrun
                cases m1 with
                | zero =>
                    cases hrun; subst hv10
                    rw [harg_eq] at hv1_eval ⊢
                    simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff]
                    refine ⟨0, ?_, by omega⟩
                    refine (@Nat.mem_rfind (fun n => (fun k => decide (k = 0)) <$> cf.eval (Nat.pair a (n + v))) 0).mpr ?_
                    refine ⟨?_, fun {j} hj => by omega⟩
                    simp only [Nat.zero_add, Functor.map, Part.mem_map_iff, decide_eq_true_eq]
                    exact ⟨0, hv1_eval, rfl⟩
                | succ _ =>
                    have hbig := hstrict' (1 + t1) (by omega)
                    rw [show 1 + t1 = t1 + 1 by omega, Function.iterate_succ_apply', hv1, hst1,
                      ite_eq_left hv10] at hbig
                    simp at hbig
              · rw [ite_eq_right hv10] at hrun
                split_ifs at hrun with hm1_ok
                · have hstrict_m1 : ∀ j < m1, rest.length <
                      ((stepEval tbl cap)^[j] ⟨0, 0, (node, Nat.pair a (m + 1), 0, 0) :: rest⟩).stack.length := by
                    intro j hj
                    have := hstrict' (j + 1 + t1) (by omega)
                    rw [Function.iterate_add_apply, hv1, Function.iterate_succ_apply, hst1,
                      ite_eq_right hv10, ite_eq_left hm1_ok] at this
                    exact this
                  have hAt_rf : CodeAt tbl node (.rfind' cf) := ⟨hnode, htag, hAtf⟩
                  have hv_rec : v ∈ (Code.rfind' cf).eval (Nat.pair a (m + 1)) :=
                    ih m1 (by omega) node (Nat.pair a (m + 1)) v (.rfind' cf) rest hAt_rf hrun hstrict_m1
                  rw [harg_eq] at hv1_eval ⊢
                  simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff] at hv_rec ⊢
                  obtain ⟨n', hn'_rf, hv_eq⟩ := hv_rec
                  obtain ⟨hn'0, hn'lt⟩ :=
                    (@Nat.mem_rfind (fun n => (fun k => decide (k = 0)) <$> cf.eval (Nat.pair a (n + (m + 1)))) n').mp hn'_rf
                  refine ⟨n' + 1, ?_, by omega⟩
                  refine (@Nat.mem_rfind (fun n => (fun k => decide (k = 0)) <$> cf.eval (Nat.pair a (n + m))) (n' + 1)).mpr ?_
                  refine ⟨?_, ?_⟩
                  · simpa [show n' + 1 + m = n' + (m + 1) by omega] using hn'0
                  · intro j hj
                    cases j with
                    | zero =>
                        simp only [Nat.zero_add, Functor.map, Part.mem_map_iff, decide_eq_false_iff_not]
                        exact ⟨v1, hv1_eval, hv10⟩
                    | succ j' =>
                        simpa [show j' + 1 + m = j' + (m + 1) by omega] using hn'lt (by omega)
                · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun
          · rw [iterate_stepEval_fail] at hrun; simp [failState] at hrun

/-- **Soundness of `runCode`:** if `runCode (compileCode c) cap x = some v`, then `v ∈ c.eval x`. -/
theorem runCode_sound {c : Code} {cap x v : ℕ}
    (h : runCode (compileCode c) cap x = some v) : v ∈ c.eval x := by
  unfold runCode at h; dsimp only at h
  split_ifs at h with hm
  · cases h
    have hxc : x ≤ cap ∧ 1 ≤ cap := by
      by_contra hnot
      have hinit : initEvalState cap x = failState := by simp [initEvalState, hnot]
      rw [hinit, iterate_stepEval_fail] at hm; simp [failState] at hm
    have hinit : initEvalState cap x = ⟨0, 0, [(0, x, 0, 0)]⟩ := by simp [initEvalState, hxc]
    rw [hinit] at hm
    obtain ⟨t, ht_le, ht_hit, ht_gt⟩ := first_return_step (tbl := compileCode c) (cap := cap)
      cap ⟨0, 0, [(0, x, 0, 0)]⟩ 0 (by simp) (by
        have hstk_len : ((stepEval (compileCode c) cap)^[cap] ⟨0, 0, [(0, x, 0, 0)]⟩).stack = [] := by
          -- Every transition to `mode = 2` has `stack = []`!
          have h2_empty : ∀ k s, s.mode < 2 → ((stepEval (compileCode c) cap)^[k] s).mode = 2 →
              ((stepEval (compileCode c) cap)^[k] s).stack = [] := by
            intro k; induction k with
            | zero => intro s h1 h2; simp at h2; omega
            | succ k' ihk =>
                intro s h1 h2
                rw [Function.iterate_succ_apply] at h2 ⊢
                by_cases hs1 : (stepEval (compileCode c) cap s).mode < 2
                · exact ihk _ hs1 h2
                · by_cases hs2 : (stepEval (compileCode c) cap s).mode = 2
                  · -- `stepEval` produced `mode = 2`, which ONLY happens when `s.mode = 1, s.stack = []`!
                    have hs1_stk : (stepEval (compileCode c) cap s).stack = [] := by
                      unfold stepEval at hs2 ⊢
                      cases hsm : s.mode with
                      | zero =>
                          cases hss : s.stack with
                          | nil => rw [hsm, hss] at hs2; simp [failState] at hs2
                          | cons fr rest =>
                              rw [hsm, hss] at hs2
                              have hcls := stepMode0_suffix (tbl := compileCode c) (cap := cap) (top := fr) (pref' := rest) (suf := [])
                              simp only [List.append_nil] at hcls
                              rcases hcls with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0, failState] at hs2
                      | succ m' =>
                          have hm' : m' = 0 := by omega
                          subst hm'
                          cases hss : s.stack with
                          | nil => rfl
                          | cons fr rest =>
                              rw [hsm, hss] at hs2
                              have hcls := stepMode1_suffix (tbl := compileCode c) (cap := cap) (v := s.retVal) (top := fr) (pref' := rest) (suf := [])
                              simp only [List.append_nil] at hcls
                              rcases hcls with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0, failState] at hs2
                    rcases hs1_eq : stepEval (compileCode c) cap s with ⟨md, rv, stk⟩
                    rw [hs1_eq] at hs2 hs1_stk; dsimp only at hs2 hs1_stk; subst hs2 hs1_stk
                    rw [iterate_stepEval_mode2]
                  · exfalso
                    have h3 : (stepEval (compileCode c) cap s).mode = 3 := by
                      unfold stepEval at hs1 hs2 ⊢
                      cases hsm : s.mode with
                      | zero =>
                          cases hss : s.stack with
                          | nil => rfl
                          | cons fr rest =>
                              have hcls := stepMode0_suffix (tbl := compileCode c) (cap := cap) (top := fr) (pref' := rest) (suf := [])
                              simp only [List.append_nil] at hcls
                              simp only [hsm, hss] at hs1 hs2 ⊢
                              rcases hcls with h0 | ⟨h0, _⟩ | ⟨h0, _⟩
                              · rw [h0]; rfl
                              · omega
                              · omega
                      | succ m' =>
                          have hm' : m' = 0 := by omega
                          subst hm'
                          cases hss : s.stack with
                          | nil => simp only [hsm, hss] at hs2; exact absurd trivial hs2
                          | cons fr rest =>
                              have hcls := stepMode1_suffix (tbl := compileCode c) (cap := cap) (v := s.retVal) (top := fr) (pref' := rest) (suf := [])
                              simp only [List.append_nil] at hcls
                              simp only [hsm, hss] at hs1 hs2 ⊢
                              rcases hcls with h0 | ⟨h0, _⟩ | ⟨h0, _⟩
                              · rw [h0]; rfl
                              · omega
                              · omega
                    have h3_abs : ∀ j (u : EvalState), u.mode = 3 → ((stepEval (compileCode c) cap)^[j] u).mode = 3 := by
                      intro j; induction j with
                      | zero => intro u hu; exact hu
                      | succ j ihj =>
                          intro u hu
                          rw [Function.iterate_succ_apply, show stepEval (compileCode c) cap u = u by unfold stepEval; rw [hu]; rfl]
                          exact ihj u hu
                    have := h3_abs k' _ h3; omega
          exact h2_empty cap ⟨0, 0, [(0, x, 0, 0)]⟩ (show 0 < 2 by omega) hm
        rw [hstk_len]; simp)
    rcases first_hit_suffix t ⟨0, 0, [(0, x, 0, 0)]⟩ [] ⟨[(0, x, 0, 0)], List.cons_ne_nil _ _, rfl⟩
        (Nat.zero_le 1) ht_hit ht_gt with hfail | ⟨w, hw⟩
    · have hfin_fail : (stepEval (compileCode c) cap)^[(cap - t) + t] ⟨0, 0, [(0, x, 0, 0)]⟩ = failState := by
        rw [Function.iterate_add_apply, hfail, iterate_stepEval_fail]
      rw [Nat.sub_add_cancel ht_le] at hfin_fail
      rw [hfin_fail] at hm; simp [failState] at hm
    · have hlt_cap : t < cap := by
        by_contra hge; have heq : t = cap := by omega
        subst heq; rw [hw] at hm; simp at hm
      have hfin : (stepEval (compileCode c) cap)^[cap] ⟨0, 0, [(0, x, 0, 0)]⟩ = ⟨2, w, []⟩ := by
        have hfin' : (stepEval (compileCode c) cap)^[(cap - t - 1) + 1 + t] ⟨0, 0, [(0, x, 0, 0)]⟩ = ⟨2, w, []⟩ := by
          rw [Function.iterate_add_apply, hw, Function.iterate_add_apply, Function.iterate_one,
            stepEval_mode1_nil, iterate_stepEval_mode2]
        rwa [show (cap - t - 1) + 1 + t = cap by omega] at hfin'
      have hw_eval := eval_sound_aux t 0 x w c [] (codeAt_compileCode c) hw (by simpa using ht_gt)
      simpa [hinit, hfin] using hw_eval

private lemma evaln_complete_aux {tbl : List ℕ} :
    ∀ (m : ℕ) (c : Code) (node x v : ℕ),
      CodeAt tbl node c →
      v ∈ Code.evaln m c x →
      ∃ steps depth valB : ℕ,
        ∀ (cap : ℕ) (rest : List EvalFrame),
          valB ≤ cap → rest.length + depth ≤ cap →
          (stepEval tbl cap)^[steps] ⟨0, 0, (node, x, 0, 0) :: rest⟩ = ⟨1, v, rest⟩ := by
  intro m; induction m with
  | zero => intro c _ x v _ h; simp [Code.evaln] at h
  | succ m ih =>
    intro c; induction c with
    | zero =>
        intro node x v hAt h
        obtain ⟨_, htag⟩ := hAt
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          pure, Option.some.injEq, exists_and_left, exists_const] at h
        refine ⟨1, 1, 0, fun cap rest _ _ => ?_⟩
        rw [Function.iterate_one, stepEval_mode0_cons]; simp only [stepMode0, htag]; rw [h.2]
    | succ =>
        intro node x v hAt h
        obtain ⟨_, htag⟩ := hAt
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          pure, Option.some.injEq, exists_and_left, exists_const] at h
        refine ⟨1, 1, x + 1, fun cap rest hval _ => ?_⟩
        rw [Function.iterate_one, stepEval_mode0_cons]; simp only [stepMode0, htag, ite_eq_left hval]; rw [← h.2]
    | left =>
        intro node x v hAt h
        obtain ⟨_, htag⟩ := hAt
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          pure, Option.some.injEq, exists_and_left, exists_const] at h
        refine ⟨1, 1, 0, fun cap rest _ _ => ?_⟩
        rw [Function.iterate_one, stepEval_mode0_cons]; simp only [stepMode0, htag, h.2]
    | right =>
        intro node x v hAt h
        obtain ⟨_, htag⟩ := hAt
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          pure, Option.some.injEq, exists_and_left, exists_const] at h
        refine ⟨1, 1, 0, fun cap rest _ _ => ?_⟩
        rw [Function.iterate_one, stepEval_mode0_cons]; simp only [stepMode0, htag, h.2]
    | pair cf cg ihf ihg =>
        intro node x v hAt h
        obtain ⟨_, htag, hAtf, hAtg⟩ := hAt
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          Seq.seq, Functor.map, Option.map_eq_some_iff, exists_and_left, exists_const] at h
        obtain ⟨_, ⟨_, ⟨v1, hv1, rfl⟩, v2, hv2, rfl⟩⟩ := h
        obtain ⟨s1, d1, b1, h1⟩ := ihf _ x v1 hAtf hv1
        obtain ⟨s2, d2, b2, h2⟩ := ihg _ x v2 hAtg hv2
        refine ⟨1 + s1 + 1 + s2 + 1, max 2 (max (d1 + 1) (d2 + 1)), max b1 (max b2 (Nat.pair v1 v2)),
          fun cap rest hval hdep => ?_⟩
        have hsp : rest.length + 2 ≤ cap := by omega
        have hr1 := h1 cap ((node, x, 1, 0) :: rest) (by omega) (by simp; omega)
        have hr2 := h2 cap ((node, x, 2, v1) :: rest) (by omega) (by simp; omega)
        rw [show 1 + s1 + 1 + s2 + 1 = 1 + (s2 + (1 + (s1 + 1))) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
        rw [stepEval_mode0_cons]; simp only [stepMode0, htag, ite_eq_left hsp]; rw [hr1]
        rw [stepEval_mode1_cons]; simp only [stepMode1, htag, ↓reduceIte, hsp]; rw [hr2]
        rw [stepEval_mode1_cons]; simp only [stepMode1, htag]
        simp [show Nat.pair v1 v2 ≤ cap by omega]
    | comp cf cg ihf ihg =>
        intro node x v hAt h
        obtain ⟨_, htag, hAtf, hAtg⟩ := hAt
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          exists_and_left, exists_const] at h
        obtain ⟨_, v1, hv1, hv2⟩ := h
        obtain ⟨s1, d1, b1, h1⟩ := ihg _ x v1 hAtg hv1
        obtain ⟨s2, d2, b2, h2⟩ := ihf _ v1 v hAtf hv2
        refine ⟨1 + s1 + 1 + s2, max 2 (max (d1 + 1) d2), max b1 b2, fun cap rest hval hdep => ?_⟩
        have hsp : rest.length + 2 ≤ cap := by omega
        have hr1 := h1 cap ((node, x, 1, 0) :: rest) (by omega) (by simp; omega)
        have hr2 := h2 cap rest (by omega) (by omega)
        rw [show 1 + s1 + 1 + s2 = s2 + (1 + (s1 + 1)) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one]
        rw [stepEval_mode0_cons]; simp only [stepMode0, htag, ite_eq_left hsp]; rw [hr1]
        rw [stepEval_mode1_cons]; simp only [stepMode1, htag]
        exact hr2
    | prec cf cg ihf ihg =>
        intro node x v hAt h
        obtain ⟨hnode, htag, hAtf, hAtg⟩ := hAt
        rcases hp : Nat.unpair x with ⟨a, n⟩
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          Nat.unpaired, hp, exists_and_left, exists_const] at h
        cases n with
        | zero =>
            obtain ⟨_, hv⟩ := h
            obtain ⟨s1, d1, b1, h1⟩ := ihf _ a v hAtf hv
            refine ⟨1 + s1, max 1 d1, b1, fun cap rest hval hdep => ?_⟩
            rw [show 1 + s1 = s1 + 1 by omega, Function.iterate_add_apply, Function.iterate_one]
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag, hp]; simp only [↓reduceIte]
            exact h1 cap rest hval (by omega)
        | succ y =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨_, v1, hv1, hv2⟩ := h
            have hAt_prec : CodeAt tbl node (.prec cf cg) := ⟨hnode, htag, hAtf, hAtg⟩
            obtain ⟨s1, d1, b1, h1⟩ := ih (.prec cf cg) node (Nat.pair a y) v1 hAt_prec hv1
            obtain ⟨s2, d2, b2, h2⟩ := ihg _ (Nat.pair a (Nat.pair y v1)) v hAtg hv2
            refine ⟨1 + s1 + 1 + s2, max 2 (max (d1 + 1) d2),
              max b1 (max b2 (max (Nat.pair a y) (max (Nat.pair y v1) (Nat.pair a (Nat.pair y v1))))),
              fun cap rest hval hdep => ?_⟩
            have hsp : rest.length + 2 ≤ cap := by omega
            have hpay : Nat.pair a y ≤ cap := by omega
            have hp1 : Nat.pair y v1 ≤ cap := by omega
            have hp2 : Nat.pair a (Nat.pair y v1) ≤ cap := by omega
            have hr1 := h1 cap ((node, x, 1, 0) :: rest) (by omega) (by simp; omega)
            have hr2 := h2 cap rest (by omega) (by omega)
            rw [show 1 + s1 + 1 + s2 = s2 + (1 + (s1 + 1)) by omega,
              Function.iterate_add_apply, Function.iterate_add_apply,
              Function.iterate_add_apply, Function.iterate_one]
            rw [stepEval_mode0_cons]; dsimp only [stepMode0]; rw [htag, hp]
            simp only [Nat.add_sub_cancel, hsp, hpay, and_self, ↓reduceIte, Nat.add_eq_zero_iff,
              one_ne_zero, and_false]
            rw [hr1, stepEval_mode1_cons]; dsimp only [stepMode1]; rw [htag, hp]
            simp only [Nat.add_sub_cancel, hp1, hp2, and_self, ↓reduceIte]
            exact hr2
    | rfind' cf ihf =>
        intro node x v hAt h
        obtain ⟨hnode, htag, hAtf⟩ := hAt
        rcases hp : Nat.unpair x with ⟨a, m0⟩
        have hx_eq : Nat.pair a m0 = x := Nat.pair_eq_of_unpair_eq hp
        simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
          Nat.unpaired, hp, exists_and_left, exists_const] at h
        obtain ⟨_, v1, hv1, hv2⟩ := h
        rw [hx_eq] at hv1
        obtain ⟨s1, d1, b1, h1⟩ := ihf _ x v1 hAtf hv1
        by_cases hv10 : v1 = 0
        · rw [ite_eq_left hv10] at hv2
          simp only [pure, Option.some.injEq] at hv2
          refine ⟨1 + s1 + 1, max 2 (d1 + 1), b1, fun cap rest hval hdep => ?_⟩
          have hsp : rest.length + 2 ≤ cap := by omega
          have hr1 := h1 cap ((node, x, 1, 0) :: rest) (by omega) (by simp; omega)
          rw [show 1 + s1 + 1 = 1 + (s1 + 1) by omega,
            Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
          rw [stepEval_mode0_cons]; simp only [stepMode0, htag, ite_eq_left hsp]; rw [hr1]
          rw [stepEval_mode1_cons]; simp only [stepMode1, htag, hp, ite_eq_left hv10, hv2]
        · rw [ite_eq_right hv10] at hv2
          have hAt_rf : CodeAt tbl node (.rfind' cf) := ⟨hnode, htag, hAtf⟩
          obtain ⟨s2, d2, b2, h2⟩ := ih (.rfind' cf) node (Nat.pair a (m0 + 1)) v hAt_rf hv2
          refine ⟨1 + s1 + 1 + s2, max 2 (max (d1 + 1) d2),
            max b1 (max b2 (max (m0 + 1) (Nat.pair a (m0 + 1)))),
            fun cap rest hval hdep => ?_⟩
          have hsp : rest.length + 2 ≤ cap := by omega
          have hm1 : m0 + 1 ≤ cap := by omega
          have hp' : Nat.pair a (m0 + 1) ≤ cap := by omega
          have hr1 := h1 cap ((node, x, 1, 0) :: rest) (by omega) (by simp; omega)
          have hr2 := h2 cap rest (by omega) (by omega)
          rw [show 1 + s1 + 1 + s2 = s2 + (1 + (s1 + 1)) by omega,
            Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one]
          rw [stepEval_mode0_cons]; simp only [stepMode0, htag, ite_eq_left hsp]; rw [hr1]
          rw [stepEval_mode1_cons]; simp only [stepMode1, htag, hp, hv10, ↓reduceIte, hm1, hp', and_self]
          exact hr2

/-- **Completeness of `runCode`:** if `v ∈ c.eval x`, then `runCode (compileCode c) cap x = some v`
for all sufficiently large `cap`. -/
theorem exists_runCode_some {c : Code} {x v : ℕ} (h : v ∈ c.eval x) :
    ∃ K, ∀ cap ≥ K, runCode (compileCode c) cap x = some v := by
  obtain ⟨m, hm⟩ := Code.evaln_complete.mp h
  obtain ⟨steps, depth, valB, hrun⟩ := evaln_complete_aux m c 0 x v (codeAt_compileCode c) hm
  refine ⟨max 1 (max x (max valB (max depth (steps + 1)))), fun cap hcap => ?_⟩
  have h1 := hrun cap [] (by omega) (by simp; omega)
  have hinit : initEvalState cap x = ⟨0, 0, [(0, x, 0, 0)]⟩ := by
    simp [initEvalState, show x ≤ cap by omega, show 1 ≤ cap by omega]
  have h1' : (stepEval (compileCode c) cap)^[(cap - (steps + 1)) + (1 + steps)] (initEvalState cap x) =
      ⟨2, v, []⟩ := by
    rw [hinit, Function.iterate_add_apply, Function.iterate_add_apply, h1, Function.iterate_one,
      show stepEval (compileCode c) cap ⟨1, v, []⟩ = ⟨2, v, []⟩ from rfl]
    exact iterate_stepEval_mode2 _ _ _ _ _
  rw [show (cap - (steps + 1)) + (1 + steps) = cap by omega] at h1'
  simp [runCode, h1']

/-! ## Section 4: Computability of `runCode` and the minimal cap `codeCap` -/

private lemma primrec_list_getD_const (L : List ℕ) : Primrec (fun i => L.getD i 0) := by
  have heq : (fun i => L.getD i 0) = fun i => (L[i]?).getD 0 := by
    funext i; rw [List.getD_eq_getElem?_getD]
  rw [heq]
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const L) Primrec.id) (Primrec.const 0)

private abbrev EvalStateRep := (ℕ × ℕ) × List EvalFrame

private def evalStateToRep (st : EvalState) : EvalStateRep :=
  ((st.mode, st.retVal), st.stack)

private def stepEvalRep (tbl : List ℕ) (cap : ℕ) (s : EvalStateRep) : EvalStateRep :=
  evalStateToRep (stepEval tbl cap ⟨s.1.1, s.1.2, s.2⟩)

private lemma primrec_stepMode0Rep (tbl : List ℕ) :
    Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) =>
      evalStateToRep (stepMode0 tbl q.1.1 q.2.1 q.2.2)) := by
  have htbl : Primrec (fun i => tbl.getD i 0) := primrec_list_getD_const tbl
  have hpair : Primrec₂ Nat.pair := Primrec₂.natPair
  have hunp1 : Primrec (fun n => (Nat.unpair n).1) := Primrec.fst.comp Primrec.unpair
  have hunp2 : Primrec (fun n => (Nat.unpair n).2) := Primrec.snd.comp Primrec.unpair
  let failR : EvalStateRep := ((3, 0), [])
  let hcap : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  let hnode : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let harg : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  let hrest : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  let h3n := Primrec.nat_mul.comp (Primrec.const 3) hnode
  let htag := htbl.comp h3n
  let hc1 := htbl.comp (Primrec.nat_add.comp h3n (Primrec.const 1))
  let hc2 := htbl.comp (Primrec.nat_add.comp h3n (Primrec.const 2))
  let hsp2 := Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.list_length.comp hrest) (Primrec.const 2)) hcap
  let hp1 := hunp1.comp harg
  let hp2 := hunp2.comp harg
  let harg' := hpair.comp hp1 (Primrec.nat_sub.comp hp2 (Primrec.const 1))
  let mkF {fa fb fc fd : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) → ℕ}
      (a : Primrec fa) (b : Primrec fb) (c : Primrec fc) (d : Primrec fd) :=
    Primrec.pair a (Primrec.pair b (Primrec.pair c d))
  have h0 : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => ((1, 0), q.2.2)) :=
    Primrec.pair (Primrec.const (1, 0)) hrest
  have h1 : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) =>
      if q.2.1.2.1 + 1 ≤ q.1.1 then ((1, q.2.1.2.1 + 1), q.2.2) else failR) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.nat_add.comp harg (Primrec.const 1)) hcap)
      (Primrec.pair (Primrec.pair (Primrec.const 1) (Primrec.nat_add.comp harg (Primrec.const 1))) hrest)
      (Primrec.const failR)
  have h2 : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) =>
      ((1, (Nat.unpair q.2.1.2.1).1), q.2.2)) :=
    Primrec.pair (Primrec.pair (Primrec.const 1) hp1) hrest
  have h3 : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) =>
      ((1, (Nat.unpair q.2.1.2.1).2), q.2.2)) :=
    Primrec.pair (Primrec.pair (Primrec.const 1) hp2) hrest
  have h4 := Primrec.ite hsp2
    (Primrec.pair (Primrec.const (0, 0))
      (Primrec.list_cons.comp (mkF hc1 harg (Primrec.const 0) (Primrec.const 0))
        (Primrec.list_cons.comp (mkF hnode harg (Primrec.const 1) (Primrec.const 0)) hrest)))
    (Primrec.const failR)
  have h5 := Primrec.ite hsp2
    (Primrec.pair (Primrec.const (0, 0))
      (Primrec.list_cons.comp (mkF hc2 harg (Primrec.const 0) (Primrec.const 0))
        (Primrec.list_cons.comp (mkF hnode harg (Primrec.const 1) (Primrec.const 0)) hrest)))
    (Primrec.const failR)
  have h6 := Primrec.ite (Primrec.eq.comp hp2 (Primrec.const 0))
    (Primrec.pair (Primrec.const (0, 0))
      (Primrec.list_cons.comp (mkF hc1 hp1 (Primrec.const 0) (Primrec.const 0)) hrest))
    (Primrec.ite (hsp2.and (Primrec.nat_le.comp harg' hcap))
      (Primrec.pair (Primrec.const (0, 0))
        (Primrec.list_cons.comp (mkF hnode harg' (Primrec.const 0) (Primrec.const 0))
          (Primrec.list_cons.comp (mkF hnode harg (Primrec.const 1) (Primrec.const 0)) hrest)))
      (Primrec.const failR))
  have h7 := h4
  have hcomb :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) h2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) h5
                (Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) h6 h7))))))
  refine hcomb.of_eq fun ⟨⟨cap, s⟩, fr, rest⟩ => ?_
  dsimp only [evalStateToRep, stepMode0, failR, failState]
  rcases tbl.getD (3 * fr.1) 0 with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte] <;> split_ifs <;> rfl

private lemma primrec_stepMode1Rep (tbl : List ℕ) :
    Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) =>
      evalStateToRep (stepMode1 tbl q.1.1 q.1.2.1.2 q.2.1 q.2.2)) := by
  have htbl : Primrec (fun i => tbl.getD i 0) := primrec_list_getD_const tbl
  have hpair : Primrec₂ Nat.pair := Primrec₂.natPair
  have hunp1 : Primrec (fun n => (Nat.unpair n).1) := Primrec.fst.comp Primrec.unpair
  have hunp2 : Primrec (fun n => (Nat.unpair n).2) := Primrec.snd.comp Primrec.unpair
  let failR : EvalStateRep := ((3, 0), [])
  let hcap : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  let hv : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  let hnode : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let harg : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  let hphase : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  let hsaved : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  let hrest : Primrec (fun q : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  let h3n := Primrec.nat_mul.comp (Primrec.const 3) hnode
  let htag := htbl.comp h3n
  let hc1 := htbl.comp (Primrec.nat_add.comp h3n (Primrec.const 1))
  let hc2 := htbl.comp (Primrec.nat_add.comp h3n (Primrec.const 2))
  let hsp2 := Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.list_length.comp hrest) (Primrec.const 2)) hcap
  let hp1 := hunp1.comp harg
  let hp2 := hunp2.comp harg
  let hr := hpair.comp hsaved hv
  let hpr1 := hpair.comp (Primrec.nat_sub.comp hp2 (Primrec.const 1)) hv
  let hpr2 := hpair.comp hp1 hpr1
  let hm1 := Primrec.nat_add.comp hp2 (Primrec.const 1)
  let hrfp := hpair.comp hp1 hm1
  let mkF {fa fb fc fd : (ℕ × EvalStateRep) × (EvalFrame × List EvalFrame) → ℕ}
      (a : Primrec fa) (b : Primrec fb) (c : Primrec fc) (d : Primrec fd) :=
    Primrec.pair a (Primrec.pair b (Primrec.pair c d))
  have h4 := Primrec.ite (Primrec.eq.comp hphase (Primrec.const 1))
    (Primrec.ite hsp2
      (Primrec.pair (Primrec.const (0, 0))
        (Primrec.list_cons.comp (mkF hc2 harg (Primrec.const 0) (Primrec.const 0))
          (Primrec.list_cons.comp (mkF hnode harg (Primrec.const 2) hv) hrest)))
      (Primrec.const failR))
    (Primrec.ite (Primrec.nat_le.comp hr hcap)
      (Primrec.pair (Primrec.pair (Primrec.const 1) hr) hrest)
      (Primrec.const failR))
  have h5 := Primrec.pair (Primrec.const (0, 0))
    (Primrec.list_cons.comp (mkF hc1 hv (Primrec.const 0) (Primrec.const 0)) hrest)
  have h6 := Primrec.ite ((Primrec.nat_le.comp hpr1 hcap).and (Primrec.nat_le.comp hpr2 hcap))
    (Primrec.pair (Primrec.const (0, 0))
      (Primrec.list_cons.comp (mkF hc2 hpr2 (Primrec.const 0) (Primrec.const 0)) hrest))
    (Primrec.const failR)
  have h7 := Primrec.ite (Primrec.eq.comp hv (Primrec.const 0))
    (Primrec.pair (Primrec.pair (Primrec.const 1) hp2) hrest)
    (Primrec.ite ((Primrec.nat_le.comp hm1 hcap).and (Primrec.nat_le.comp hrfp hcap))
      (Primrec.pair (Primrec.const (0, 0))
        (Primrec.list_cons.comp (mkF hnode hrfp (Primrec.const 0) (Primrec.const 0)) hrest))
      (Primrec.const failR))
  have hcomb :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) h5
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) h6 h7))
  refine hcomb.of_eq fun ⟨⟨cap, s⟩, fr, rest⟩ => ?_
  dsimp only [evalStateToRep, stepMode1, failR, failState]
  rcases tbl.getD (3 * fr.1) 0 with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte] <;> split_ifs <;> rfl

private lemma primrec₂_stepEvalRep (tbl : List ℕ) : Primrec₂ (stepEvalRep tbl) := by
  let failR : EvalStateRep := ((3, 0), [])
  have h0_aux : Primrec₂ (fun (p : ℕ × EvalStateRep) (x : EvalFrame × List EvalFrame) =>
      evalStateToRep (stepMode0 tbl p.1 x.1 x.2)) := primrec_stepMode0Rep tbl
  have h1_aux : Primrec₂ (fun (p : ℕ × EvalStateRep) (x : EvalFrame × List EvalFrame) =>
      evalStateToRep (stepMode1 tbl p.1 p.2.1.2 x.1 x.2)) := primrec_stepMode1Rep tbl
  have hmode0 :=
    Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const failR) h0_aux
  have hmode1 :=
    Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
      (Primrec.pair (Primrec.pair (Primrec.const 2) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const []))
      h1_aux
  refine Primrec₂.mk ?_
  refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
    hmode0
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
      hmode1 Primrec.snd)).of_eq fun ⟨cap, ⟨md, rv⟩, stk⟩ => ?_
  cases md with
  | zero => cases stk <;> rfl
  | succ m' => cases m' with
    | zero => cases stk <;> rfl
    | succ _ => rfl

theorem primrec₂_runCode (tbl : List ℕ) : Primrec₂ (runCode tbl) := by
  have hinit : Primrec (fun p : ℕ × ℕ => evalStateToRep (initEvalState p.1 p.2)) := by
    refine (Primrec.ite
      ((Primrec.nat_le.comp Primrec.snd Primrec.fst).and (Primrec.nat_le.comp (Primrec.const 1) Primrec.fst))
      (Primrec.pair (Primrec.const (0, 0))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 0)
            (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 0) (Primrec.const 0))))
          (Primrec.const [])))
      (Primrec.const ((3, 0), []))).of_eq fun ⟨cap, x⟩ => by
      unfold evalStateToRep initEvalState; split_ifs <;> rfl
  have hiter : Primrec (fun p : ℕ × ℕ =>
      (stepEvalRep tbl p.1)^[p.1] (evalStateToRep (initEvalState p.1 p.2))) :=
    Primrec.nat_iterate Primrec.fst hinit
      ((primrec₂_stepEvalRep tbl).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hiter_eq : ∀ cap x,
      (stepEvalRep tbl cap)^[cap] (evalStateToRep (initEvalState cap x)) =
      evalStateToRep ((stepEval tbl cap)^[cap] (initEvalState cap x)) := by
    intro cap x
    suffices ∀ k st, (stepEvalRep tbl cap)^[k] (evalStateToRep st) =
        evalStateToRep ((stepEval tbl cap)^[k] st) from this cap (initEvalState cap x)
    intro k; induction k with
    | zero => intro st; rfl
    | succ k ih => intro st; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih _
  refine Primrec₂.mk ?_
  refine (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hiter)) (Primrec.const 2))
    (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp hiter)))
    (Primrec.const Option.none)).of_eq fun ⟨cap, x⟩ => ?_
  dsimp only [runCode]
  rw [hiter_eq]
  rfl

/-- Minimal cap `K` at which `runCode (compileCode c) K x` succeeds, for a total `c`. -/
noncomputable def codeCap (c : Code) (htot : ∀ x, ∃ v, v ∈ c.eval x) (x : ℕ) : ℕ :=
  Nat.find (show ∃ cap, (runCode (compileCode c) cap x).isSome from by
    obtain ⟨v, hv⟩ := htot x
    obtain ⟨K, hK⟩ := exists_runCode_some hv
    exact ⟨K, by rw [hK K le_rfl]; rfl⟩)

theorem runCode_codeCap_eq {c : Code} {f : ℕ → ℕ} (hcf : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    runCode (compileCode c) (codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x) x = some (f x) := by
  have hspec := Nat.find_spec (show ∃ cap, (runCode (compileCode c) cap x).isSome from by
    obtain ⟨K, hK⟩ := exists_runCode_some (show f x ∈ c.eval x by rw [hcf]; exact Part.mem_some _)
    exact ⟨K, by rw [hK K le_rfl]; rfl⟩)
  cases hrun : runCode (compileCode c) (codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x) x with
  | none => rw [codeCap] at hrun; rw [hrun] at hspec; simp at hspec
  | some v =>
      have hv := runCode_sound hrun
      rw [hcf] at hv
      have : v = f x := Part.mem_some_iff.mp hv
      rw [this]

theorem runCode_of_ge_codeCap {c : Code} {f : ℕ → ℕ} (hcf : ∀ x, c.eval x = Part.some (f x))
    {x cap : ℕ} (hcap : codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x ≤ cap) :
    runCode (compileCode c) cap x = some (f x) :=
  runCode_mono hcap (runCode_codeCap_eq hcf x)

theorem runCode_of_lt_codeCap {c : Code} (htot : ∀ x, ∃ v, v ∈ c.eval x) {x cap : ℕ}
    (hlt : cap < codeCap c htot x) : runCode (compileCode c) cap x = Option.none := by
  have hmin := Nat.find_min (show ∃ cap, (runCode (compileCode c) cap x).isSome from by
    obtain ⟨v, hv⟩ := htot x
    obtain ⟨K, hK⟩ := exists_runCode_some hv
    exact ⟨K, by rw [hK K le_rfl]; rfl⟩) hlt
  cases h : runCode (compileCode c) cap x with
  | none => rfl
  | some _ => simp [h] at hmin

theorem codeCap_pos (c : Code) (htot : ∀ x, ∃ v, v ∈ c.eval x) (x : ℕ) :
    1 ≤ codeCap c htot x := by
  by_contra hlt
  have h0 : codeCap c htot x = 0 := by omega
  have hspec := Nat.find_spec (show ∃ cap, (runCode (compileCode c) cap x).isSome from by
    obtain ⟨v, hv⟩ := htot x
    obtain ⟨K, hK⟩ := exists_runCode_some hv
    exact ⟨K, by rw [hK K le_rfl]; rfl⟩)
  change (runCode (compileCode c) (codeCap c htot x) x).isSome = true at hspec
  rw [h0] at hspec
  simp [runCode, initEvalState, failState] at hspec

theorem computable_codeCap (c : Code) (htot : ∀ x, ∃ v, v ∈ c.eval x) :
    Computable (codeCap c htot) := by
  have hrf : Partrec (fun x : ℕ => Nat.rfind (fun cap => (Part.some (runCode (compileCode c) cap x).isSome : Part Bool))) :=
    Partrec.rfind (Primrec.option_isSome.comp
      ((primrec₂_runCode (compileCode c)).comp Primrec.snd Primrec.fst)).to_comp
  refine hrf.of_eq fun x => ?_
  show Nat.rfind (fun cap => Part.some (runCode (compileCode c) cap x).isSome) =
      Part.some (codeCap c htot x)
  rw [Part.eq_some_iff]
  exact (@Nat.mem_rfind (fun cap => Part.some (runCode (compileCode c) cap x).isSome)
    (codeCap c htot x)).mpr
    ⟨Part.mem_some_iff.mpr (Nat.find_spec (show ∃ cap, (runCode (compileCode c) cap x).isSome from by
        obtain ⟨v, hv⟩ := htot x; obtain ⟨K, hK⟩ := exists_runCode_some hv
        exact ⟨K, by rw [hK K le_rfl]; rfl⟩)).symm,
     fun {m} hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min _ hm)).symm⟩

/-- Extract a total `Nat.Partrec.Code` from `Computable f` for `f : ℕ → ℕ`. -/
theorem exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ x, c.eval x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  exact ⟨c, fun x => congrFun hc x⟩

/-! ## Section 5: `AlmostLinear` closure under logarithmic factors -/

private lemma nat_log2_le_rpow (N k : ℕ) :
    ((Nat.log 2 (N + 2) + 1 : ℕ) : ℝ) ≤ (2 ^ (k + 1) : ℕ) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
  set r := Nat.log 2 (N + 2)
  have h2r : (2 : ℝ) ^ r ≤ (N : ℝ) + 2 := by
    have hnat : 2 ^ r ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hnat
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  set y : ℝ := (r : ℝ) * Real.log 2 / ((k : ℝ) + 1)
  have hexp : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have h2_eq : Real.exp y = ((2 : ℝ) ^ r) ^ (1 / ((k : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [y]; ring
  have hrpow_le : Real.exp y ≤ ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
    rw [h2_eq]
    exact Real.rpow_le_rpow (by positivity) h2r (by positivity)
  have h2k_ge : (2 * ((k : ℝ) + 1)) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
    have hnat : 2 * (k + 1) ≤ 2 ^ (k + 1) := by
      clear hk_pos y hexp h2_eq hrpow_le
      induction k with
      | zero => omega
      | succ k' ih =>
          calc 2 * (k' + 1 + 1) ≤ 2 * (2 * (k' + 1)) := by omega
            _ ≤ 2 * 2 ^ (k' + 1) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k' + 1 + 1) := by rw [Nat.pow_succ 2 (k' + 1), Nat.mul_comm]
    exact_mod_cast hnat
  have hlin : ((r : ℝ) + 1) ≤ (2 * ((k : ℝ) + 1)) * (y + 1) := by
    have h1 : (r : ℝ) / (2 * ((k : ℝ) + 1)) ≤ y := by
      dsimp only [y]
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hprod_nn : (0 : ℝ) ≤ (r : ℝ) * ((k : ℝ) + 1) := by positivity
      nlinarith
    have h2 : (r : ℝ) ≤ (2 * ((k : ℝ) + 1)) * y := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
      have hcancel : 2 * ((k : ℝ) + 1) * ((r : ℝ) / (2 * ((k : ℝ) + 1))) = (r : ℝ) := by field_simp
      linarith
    nlinarith
  have hy1_nn : (0 : ℝ) ≤ y + 1 := by
    have : (0 : ℝ) ≤ y := by dsimp only [y]; positivity
    linarith
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  calc (r : ℝ) + 1 ≤ (2 * ((k : ℝ) + 1)) * (y + 1) := hlin
    _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * (y + 1) := mul_le_mul_of_nonneg_right h2k_ge hy1_nn
    _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * Real.exp y := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- Multiplying an almost-linear bound by `Nat.log 2 (N + 2) + 1` preserves `AlmostLinear`. -/
theorem AlmostLinear.mul_log {α : Type*} [Primcodable α] {T : α → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (fun p N => (Nat.log 2 (N + 2) + 1) * T p N) := by
  obtain ⟨C, hC, hbound⟩ := hT
  have hpow2 : Computable (fun k : ℕ => 2 ^ (2 * k + 2)) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
        (Computable.const 2))
  have h2k1 : Computable (fun k : ℕ => 2 * k + 1) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (Computable.const 1)
  refine ⟨fun p k => 2 ^ (2 * k + 2) * C p (2 * k + 1),
    Primrec.nat_mul.to_comp.comp (hpow2.comp Computable.snd)
      (hC.comp Computable.fst (h2k1.comp Computable.snd)),
    fun p N k => ?_⟩
  have hlog := nat_log2_le_rpow N (2 * k + 1)
  have hTk := hbound p N (2 * k + 1)
  have hden : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [hden] at hTk
  have hexp_sum : 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) + (1 + 1 / (2 * ((k : ℝ) + 1))) =
      1 + 1 / ((k : ℝ) + 1) := by
    rw [hden]; field_simp; ring
  have hrpow_mul : ((N : ℝ) + 2) ^ (1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
      ((N : ℝ) + 2) ^ (1 + 1 / (2 * ((k : ℝ) + 1))) =
      ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    rw [← Real.rpow_add (by positivity), hexp_sum]
  push_cast
  have hmul := mul_le_mul hlog hTk (Nat.cast_nonneg _) (by positivity)
  have h2eq : (2 * k + 1) + 1 = 2 * k + 2 := by omega
  rw [h2eq] at hmul
  push_cast at hmul hrpow_mul ⊢
  calc (((Nat.log 2 (N + 2) : ℝ) + 1) * (T p N : ℝ))
      ≤ ((2 : ℝ) ^ (2 * k + 2) * ((N : ℝ) + 2) ^ (1 / (2 * (k : ℝ) + 1 + 1))) *
          ((C p (2 * k + 1) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / (2 * ((k : ℝ) + 1)))) := hmul
    _ = ((2 : ℝ) ^ (2 * k + 2) * (C p (2 * k + 1) : ℝ)) *
          (((N : ℝ) + 2) ^ (1 / (2 * (k : ℝ) + 1 + 1)) *
            ((N : ℝ) + 2) ^ (1 + 1 / (2 * ((k : ℝ) + 1)))) := by ring
    _ = ((2 : ℝ) ^ (2 * k + 2) * (C p (2 * k + 1) : ℝ)) *
          ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by rw [hrpow_mul]

/-- `a * (N + 1) * (Nat.log 2 (N + 2) + 1) + b` is `AlmostLinear`. -/
theorem AlmostLinear.linear_log {α : Type*} [Primcodable α] (a b : ℕ) :
    AlmostLinear (fun (_ : α) N => a * (N + 1) * (Nat.log 2 (N + 2) + 1) + b) := by
  have hlin : AlmostLinear (fun (_ : α) N => a * (N + 1)) :=
    AlmostLinear.of_le (fun _ N => by rw [Nat.mul_add, Nat.mul_one])
      (AlmostLinear.linear_nat a a)
  have hml := AlmostLinear.mul_log hlin
  exact AlmostLinear.add
    (AlmostLinear.of_le (fun _ N => by rw [Nat.mul_comm]) hml)
    (AlmostLinear.const b)

end

end MinorDecomp
