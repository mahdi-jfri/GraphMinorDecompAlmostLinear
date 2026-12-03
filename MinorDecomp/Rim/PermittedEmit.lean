module

public import MinorDecomp.Rim.Theorem91
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Runtime Word-RAM formula emitter for `permittedPairFormula d`

This file provides:
1. A reusable constant-list Word-RAM emitter `emitConstProc xs` (`emitConstSpec`,
   `emitConstProc_meets`) that writes any fixed list `xs : List ℕ` into
   `Assn.free p (xs.length + r)` in `9 * xs.length + 4` steps, proved once by induction on `xs`.
2. Exact decomposition of `(permittedPairFormula d).encode` into five fixed constant segments
   (independent of `d`), `d` copies of tag `10` (`exV`), and three `vNotInBound` loops (`5 * d + 2`
   words each).
3. A single deterministic `Module String` `permittedEmitMod` (independent of `d`) whose entry
   `emitPermittedPair` writes `(permittedPairFormula d).encode` at run time from `d` in linear
   time `O(d + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep MinorDecomp.Mso

namespace MinorDecomp

/-! ## Generic constant-list emitter -/

/-- Statement sequence writing each word of `xs` consecutively starting at address `reg 0`,
advancing `reg 0` by `xs.length`. -/
def emitConstLoop : List ℕ → Stmt
  | [] => .nop
  | x :: tl =>
    .seq (.store (.reg 0) (.const x))
      (.seq (.assign 0 (.bin .add (.reg 0) (.const 1)))
        (emitConstLoop tl))

/-- Procedure taking `[p]`, writing the fixed constant list `xs` at `[p, p + xs.length)`, and
returning `p + xs.length`. -/
def emitConstProc (xs : List ℕ) : Stmt :=
  .seq (emitConstLoop xs) (.ret (.reg 0))

theorem emitConstLoop_noRand : ∀ xs : List ℕ, (emitConstLoop xs).NoRand
  | [] => trivial
  | _ :: tl => ⟨trivial, ⟨trivial, emitConstLoop_noRand tl⟩⟩

theorem emitConstProc_noRand (xs : List ℕ) : (emitConstProc xs).NoRand :=
  ⟨emitConstLoop_noRand xs, trivial⟩

/-- Specification of `emitConstProc xs`: writes `xs` into `Assn.free p (xs.length + r)` and
returns `p + xs.length` in `9 * xs.length + 4` steps. -/
def emitConstSpec (w : ℕ) (xs : List ℕ) : Spec (ℕ × ℕ) where
  pre := fun (p, r) args =>
    ⌜args = [p] ∧ p + xs.length < 2 ^ w ∧ 1 < 2 ^ w ∧ (∀ x ∈ xs, x < 2 ^ w)⌝ *
    Assn.free p (xs.length + r) * $ ((9 * xs.length + 4 : ℕ) : ℤ)
  post := fun (p, r) args v =>
    ⌜args = [p] ∧ v = p + xs.length⌝ *
    Assn.list p xs * Assn.free (p + xs.length) r

private theorem emitConstLoop_tri {w : ℕ} {P : Program} :
    ∀ (xs : List ℕ) (p r : ℕ) (ρ : Regs) (c : ℤ),
      ρ 0 = p → p + xs.length < 2 ^ w → 1 < 2 ^ w → (∀ x ∈ xs, x < 2 ^ w) →
      Tri w P
        (fun ρ' => ⌜ρ' = ρ⌝ * $ (c + (9 * xs.length + 1 : ℕ)) * Assn.free p (xs.length + r))
        (emitConstLoop xs)
        (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ 0 (p + xs.length)⌝ * $ c *
          (Assn.list p xs * Assn.free (p + xs.length) r))
  | [], p, r, ρ, c, hρ0, _, _, _ => by
    have hupd : Function.update ρ 0 p = ρ := by
      funext k; by_cases hk : k = 0 <;> simp [hk, hρ0]
    refine (Tri.nop (w := w) (p := P) (ρ := ρ) (c := c + 1) (H := Assn.free p r)).mono_pre (fun ρ' => ?_)
      |>.mono_post (fun o ρ' => ?_)
    · simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.cast_one]
      exact le_rfl
    · simp only [List.length_nil, Nat.add_zero, Assn.list_nil, one_mul, hupd, add_sub_cancel_right]
      exact le_rfl
  | x :: tl, p, r, ρ, c, hρ0, hfit, hw1, hwords => by
    have hx : x < 2 ^ w := hwords x (List.mem_cons_self ..)
    have htl_words : ∀ y ∈ tl, y < 2 ^ w := fun y hy => hwords y (List.mem_cons_of_mem x hy)
    have hfit_tl : (p + 1) + tl.length < 2 ^ w := by simp at hfit ⊢; wr_omega
    have hp1_lt : p + 1 < 2 ^ w := by simp at hfit; wr_omega
    have hfree_split : Assn.free p ((x :: tl).length + r) =
        (p ↦ 0) * Assn.free (p + 1) (tl.length + r) := by
      have hlen : (x :: tl).length + r = 1 + (tl.length + r) := by simp; wr_omega
      rw [hlen, Assn.free_add']; simp [Assn.free]
    -- Step 1: `store`
    have hst := Tri.store (w := w) (p := P) (ρ := ρ) (c := c + (9 * tl.length + 9 : ℕ))
      (H := Assn.free (p + 1) (tl.length + r)) (a := .reg 0) (e := .const x)
      (x := p) (v₀ := 0) (v := x)
      (hρ0 ▸ EvalsTo.reg 0) (EvalsTo.const hx)
    -- Step 2: `assign`
    have hasg := Tri.assign (w := w) (p := P) (ρ := ρ) (c := c + (9 * tl.length + 5 : ℕ))
      (H := (p ↦ x) * Assn.free (p + 1) (tl.length + r))
      (r := 0) (e := .bin .add (.reg 0) (.const 1)) (v := p + 1)
      (EvalsTo.bin (hρ0 ▸ EvalsTo.reg 0) (EvalsTo.const hw1) hp1_lt)
    -- Step 3: recursive tail framed with `(p ↦ x)`
    have hih := (emitConstLoop_tri (P := P) tl (p + 1) r (Function.update ρ 0 (p + 1)) c
      (by simp) hfit_tl hw1 htl_words).frame (p ↦ x)
    -- Combine Steps 2 and 3
    have h23 : Tri w P
        (fun ρ' => ⌜ρ' = ρ⌝ * $ (c + (9 * tl.length + 6 : ℕ)) *
          ((p ↦ x) * Assn.free (p + 1) (tl.length + r)))
        (.seq (.assign 0 (.bin .add (.reg 0) (.const 1))) (emitConstLoop tl))
        (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ 0 (p + (x :: tl).length)⌝ * $ c *
          (Assn.list p (x :: tl) * Assn.free (p + (x :: tl).length) r)) := by
      refine (Tri.seq_normal (R := fun ρ' =>
          ⌜ρ' = Function.update ρ 0 (p + 1)⌝ * $ (c + (9 * tl.length + 1 : ℕ)) *
          ((p ↦ x) * Assn.free (p + 1) (tl.length + r)))
        (hasg.mono_post (fun o ρ' => ?_))
        ((hih.mono_pre (fun ρ' => le_of_eq (by ac_rfl))).mono_post (fun o ρ' => ?_))).mono_pre
        (fun ρ' => ?_)
      · have hsub : c + (9 * tl.length + 5 : ℕ) -
            ((Expr.bin .add (.reg 0) (.const 1)).size + 1) = c + (9 * tl.length + 1 : ℕ) := by
          simp [Expr.size]; wr_omega
        rw [hsub, Assn.pure_and]
        exact le_of_eq (by ac_rfl)
      · have hupd2 : Function.update (Function.update ρ 0 (p + 1)) 0 (p + 1 + tl.length) =
            Function.update ρ 0 (p + (x :: tl).length) := by
          rw [Function.update_idem]; congr 1; simp; wr_omega
        have hlen : p + 1 + tl.length = p + (x :: tl).length := by simp; wr_omega
        rw [hupd2, hlen, Assn.list_cons]
        exact le_of_eq (by ac_rfl)
      · have hcred : $ (c + (9 * tl.length + 6 : ℕ)) =
            $ (1 : ℤ) * $ (c + (9 * tl.length + 5 : ℕ)) := by
          rw [← Assn.credits_add]; congr 1; wr_omega
        rw [hcred]; exact le_of_eq (by ac_rfl)
    -- Combine Step 1 with Steps 2–3
    refine (Tri.seq_normal
      (R := fun ρ' => ⌜ρ' = ρ⌝ * $ (c + (9 * tl.length + 6 : ℕ)) *
        ((p ↦ x) * Assn.free (p + 1) (tl.length + r)))
      (hst.mono_post (fun o ρ' => ?_)) h23).mono_pre (fun ρ' => ?_)
    · have hsub : c + (9 * tl.length + 9 : ℕ) -
          ((Expr.reg 0).size + (Expr.const x).size + 1) = c + (9 * tl.length + 6 : ℕ) := by
        simp [Expr.size]; wr_omega
      rw [hsub, Assn.pure_and]
      exact le_of_eq (by ac_rfl)
    · rw [hfree_split]
      have hcred : $ (c + (9 * (x :: tl).length + 1 : ℕ)) =
          $ (1 : ℤ) * $ (c + (9 * tl.length + 9 : ℕ)) := by
        rw [← Assn.credits_add]; congr 1; simp; wr_omega
      rw [hcred]; exact le_of_eq (by ac_rfl)

/-- `emitConstProc xs` meets `emitConstSpec w xs` for every constant list `xs`. -/
theorem emitConstProc_meets {w : ℕ} {P : Program} {f : ℕ} (xs : List ℕ)
    (hp : P.procs[f]? = some (emitConstProc xs)) :
    Meets w P f (emitConstSpec w xs) := by
  refine ⟨emitConstProc xs, hp, fun ⟨p, r⟩ args => ?_⟩
  refine (Tri.pure_pre
    (φ := args = [p] ∧ p + xs.length < 2 ^ w ∧ 1 < 2 ^ w ∧ (∀ x ∈ xs, x < 2 ^ w))
    (P := fun ρ => ⌜ρ = argRegs args⌝ * Assn.free p (xs.length + r) * $ ((9 * xs.length + 4 : ℕ) : ℤ))
    fun ⟨harg, hfit, hw1, hwords⟩ => ?_).mono_pre
    (fun ρ => by simp only [emitConstSpec]; exact le_of_eq (by ac_rfl))
  subst harg
  have hρ0 : argRegs [p] 0 = p := rfl
  refine (Tri.seq_normal
    (R := fun ρ' => ⌜ρ' = Function.update (argRegs [p]) 0 (p + xs.length)⌝ * $ (2 : ℤ) *
      (Assn.list p xs * Assn.free (p + xs.length) r))
    ((emitConstLoop_tri (P := P) xs p r (argRegs [p]) 2 hρ0 hfit hw1 hwords).mono_post
      (fun o ρ' => by rw [Assn.pure_and]; exact le_of_eq (by ac_rfl)))
    (Tri.ret (w := w) (p := P) (ρ := Function.update (argRegs [p]) 0 (p + xs.length))
      (c := 2) (H := Assn.list p xs * Assn.free (p + xs.length) r) (e := .reg 0)
      (v := p + xs.length)
      (Function.update_self 0 (p + xs.length) (argRegs [p]) ▸ EvalsTo.reg 0))).mono_pre
    (fun ρ' => ?_) |>.mono_post (fun o ρ' => ?_)
  · have hcred : $ ((9 * xs.length + 4 : ℕ) : ℤ) =
        $ (1 : ℤ) * $ ((2 : ℤ) + (9 * xs.length + 1 : ℕ)) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcred]; exact le_of_eq (by ac_rfl)
  · simp only [Expr.size, Nat.cast_add, Nat.cast_one, show (2 : ℤ) - (1 + 1) = 0 by wr_omega,
      Assn.credits_zero, mul_one, emitConstSpec]
    refine Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
    rw [ho, mul_assoc]
    exact Assn.le_pure_mul (by simp [Outcome.value]) (le_of_eq (by ac_rfl))

/-! ## Exact decomposition of `(permittedPairFormula d).encode` -/

/-- Words emitted for `(vNotInBound 0 base d hk).encodeBody`: `5 * d + 2` words. -/
def vNotInBoundWords (base d : ℕ) : List ℕ :=
  ((List.range d).flatMap fun i => [9, 8, 0, 0, base + i]) ++ [8, 7]

theorem vNotInBoundWords_length (base d : ℕ) :
    (vNotInBoundWords base d).length = 5 * d + 2 := by
  unfold vNotInBoundWords
  rw [List.length_append]
  have h : ((List.range d).flatMap fun i => [9, 8, 0, 0, base + i]).length = 5 * d := by
    induction d with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; wr_omega
  rw [h]; rfl

theorem encodeBody_conj {lv le nv ne nV nE : ℕ} (fs : List (Formula lv le nv ne nV nE)) :
    (Formula.conj fs).encodeBody =
      (fs.flatMap fun φ => 9 :: φ.encodeBody) ++ [8, 7] := by
  induction fs with
  | nil => rfl
  | cons φ tl ih =>
    simp only [Formula.conj, Formula.encodeBody, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

theorem encodeBody_exVN {lv le nv ne nV nE : ℕ} :
    ∀ (k : ℕ) (φ : Formula lv le (nv + k) ne nV nE),
      (exVN k φ).encodeBody = List.replicate k 10 ++ φ.encodeBody
  | 0, φ => rfl
  | k + 1, φ => by
    simp only [exVN, encodeBody_exVN k (.exV φ), Formula.encodeBody, List.replicate_succ']
    simp [List.append_assoc]

theorem encodeBody_vNotInBound {lv le nv ne nV nE : ℕ} (v : Fin nv) (hv : v.1 = 0)
    (base d : ℕ) (hk : base + d ≤ nv) :
    (vNotInBound v base d hk : Formula lv le nv ne nV nE).encodeBody =
      vNotInBoundWords base d := by
  unfold vNotInBound vNotInBoundWords
  rw [encodeBody_conj]
  congr 1
  rw [List.flatMap_map]
  have hfin : (List.finRange d).flatMap (fun i : Fin d =>
      9 :: (Formula.neg (Formula.vEq v ⟨base + i.1, by wr_omega⟩) :
        Formula lv le nv ne nV nE).encodeBody) =
      (List.range d).flatMap fun i => [9, 8, 0, 0, base + i] := by
    have hmap : List.finRange d = (List.range d).attach.map fun ⟨i, hi⟩ =>
        ⟨i, List.mem_range.mp hi⟩ := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    rw [hmap, List.flatMap_map]
    have h1 : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < d),
        l.attach.flatMap (fun x => [9, 8, 0, 0, base + x.1]) =
          l.flatMap (fun i => [9, 8, 0, 0, base + i]) := by
      intro l hl; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
        congr 1
        exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
    have h2 : (List.range d).attach.flatMap (fun x =>
        9 :: (Formula.neg (Formula.vEq v ⟨base + x.1, by have := List.mem_range.mp x.2; wr_omega⟩) :
          Formula lv le nv ne nV nE).encodeBody) =
        (List.range d).attach.flatMap (fun x => [9, 8, 0, 0, base + x.1]) := by
      congr 1; funext x; simp [Formula.encodeBody, hv]
    rw [h2]
    exact h1 (List.range d) (fun _ h => List.mem_range.mp h)
  exact hfin

/-- Fixed clauses 1–11 of `permittedPairFormula` (independent of `d`). -/
def permStaticClauses1to11 : List (Formula 7 4 0 0 2 2) :=
  [ Formula.allV (Formula.iff (.vMem 0 0) (.exE (.and (.eMem 0 1) (.inc 0 0)))),
    Formula.allE (Formula.imp (.eMem 0 1)
      (.and (Formula.or (.eLab 0 0) (.eLab 1 0))
        (.exV (.exV (.and (.neg (.vEq 1 0)) (.and (.inc 1 0) (.inc 0 0))))))),
    Formula.allV (Formula.imp (.vMem 0 0)
      (.exE (.exE (.and (.neg (.eEq 1 0))
        (.and (.eMem 1 1) (.and (.eMem 0 1)
          (.and (.inc 0 1) (.and (.inc 0 0)
            (Formula.allE (Formula.imp (.and (.eMem 0 1) (.inc 0 0))
              (Formula.or (.eEq 0 2) (.eEq 0 1)))))))))))),
    .exV (.exV (.exV (.exV (Formula.conj [
      .vMem 3 0, .vMem 2 0, .vMem 1 0, .vMem 0 0,
      .neg (.vEq 3 2), .neg (.vEq 3 1), .neg (.vEq 3 0),
      .neg (.vEq 2 1), .neg (.vEq 2 0), .neg (.vEq 1 0)])))),
    Formula.vConnectedInE 0 1,
    Formula.allV (Formula.imp (.vMem 0 1) (Formula.or (.vLab 3 0) (.vLab 4 0))),
    Formula.vSubset 0 1,
    Formula.allV (Formula.imp (.and (.vMem 0 1) (.neg (.vMem 0 0))) (.vLab 3 0)),
    Formula.allE (Formula.imp (.eMem 0 0)
      (.and (.eLab 0 0) (Formula.allV (Formula.imp (.inc 0 0) (.vMem 0 1))))),
    Formula.eDisjoint 0 1,
    Formula.allE (Formula.imp (.eLab 0 0)
      (Formula.imp (.exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))) (.eMem 0 0))) ]

/-- Fixed antecedent of clause 12 of `permittedPairFormula` (independent of `d`). -/
def permClause12Ant : Formula 7 4 0 0 3 2 :=
  Formula.conj [
    Formula.vSubset 0 1,
    Formula.vNonempty 0,
    .exV (.and (.vMem 0 1) (.neg (.vMem 0 0))),
    .exE (.exE (Formula.conj [
      .neg (.eEq 1 0),
      .eMem 1 1, .eMem 0 1,
      .exV (.and (.inc 0 1) (.vMem 0 0)),
      .exV (.and (.inc 0 1) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
      .exV (.and (.inc 0 0) (.vMem 0 0)),
      .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
      Formula.allE (Formula.imp
        (Formula.conj [
          .eMem 0 1,
          .exV (.and (.inc 0 0) (.vMem 0 0)),
          .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))])
        (Formula.or (.eEq 0 2) (.eEq 0 1)))])) ]

/-- Fixed clause 13 of `permittedPairFormula` (independent of `d`). -/
def permClause13 : Formula 7 4 0 0 2 2 :=
  .exVS (.exES (Formula.conj [
    Formula.allV (Formula.iff (.vMem 0 0)
      (Formula.or (.vLab 6 0)
        (.and (Formula.disj [.vLab 1 0, .vLab 2 0, .vLab 3 0, .vLab 4 0, .vLab 5 0])
          (.neg (.and (.vMem 0 2) (.neg (.vMem 0 1))))))),
    Formula.allE (Formula.iff (.eMem 0 0)
      (Formula.or
        (.and (Formula.disj [.eLab 0 0, .eLab 1 0, .eLab 2 0]) (.neg (.eMem 0 1)))
        (.and (.eLab 3 0) (.exV (.and (.vMem 0 1) (.inc 0 0)))))),
    Formula.noK5NoK33InE 0 0 ]))

/-- Constant segment 1 of `(permittedPairFormula d).encode`: header, clauses 1–11, and clause 12
prefix up to `exVN d`. -/
def permPart1 : List ℕ :=
  [7, 4, 0, 0, 1, 2, 12] ++
  (permStaticClauses1to11.flatMap fun φ => 9 :: φ.encodeBody) ++
  [9, 8, 12, 8, 8, 9, 8, 8] ++ permClause12Ant.encodeBody ++ [8]

/-- Constant segment 2: between `exVN d` and the first `vNotInBound 0 1 d`. -/
def permPart2 : List ℕ :=
  [12, 9] ++ (Formula.vSubset 0 3 : Formula 7 4 0 0 4 2).encodeBody ++
  [9, 8, 10, 8, 8, 9, 8, 8, 9, 5, 0, 1]

/-- Constant segment 3: between the first and second `vNotInBound 0 1 d`. -/
def permPart3 : List ℕ :=
  [8, 5, 0, 0, 9, 8, 10, 8, 8, 9, 8, 8, 9, 5, 0, 2, 9, 8, 5, 0, 1]

/-- Constant segment 4: between the second `vNotInBound 0 1 d` and `vNotInBound 0 2 d`. -/
def permPart4 : List ℕ :=
  [8, 8, 5, 0, 0, 9, 8, 10, 8, 8, 9, 8, 8, 5, 0, 0, 8, 8, 10, 8, 8, 9, 8, 8, 9, 5, 0, 3, 9]

/-- Constant segment 5: after `vNotInBound 0 2 d` through clause 13 and closing `[8, 7]`. -/
def permPart5 : List ℕ :=
  (Formula.vAdjInE 1 0 0 : Formula 7 4 2 0 4 2).encodeBody ++
  [8, 5, 0, 0, 8, 7, 9] ++ permClause13.encodeBody ++ [8, 7]

private lemma encodeBody_vSubset_shift (nv : ℕ) :
    (Formula.vSubset 0 3 : Formula 7 4 nv 0 4 2).encodeBody =
      (Formula.vSubset 0 3 : Formula 7 4 0 0 4 2).encodeBody := rfl

private lemma encodeBody_vAdjInE_shift (nv : ℕ) :
    (Formula.vAdjInE 1 0 0 : Formula 7 4 (nv + 2) 0 4 2).encodeBody =
      (Formula.vAdjInE 1 0 0 : Formula 7 4 2 0 4 2).encodeBody := rfl

/-- Exact structural decomposition of `(permittedPairFormula d).encode` for all `d`. -/
theorem permittedPairFormula_encode_eq (d : ℕ) :
    (permittedPairFormula d).encode =
      permPart1 ++ List.replicate d 10 ++ permPart2 ++ vNotInBoundWords 1 d ++
      permPart3 ++ vNotInBoundWords 1 d ++ permPart4 ++ vNotInBoundWords 2 d ++ permPart5 := by
  let c12 : Formula 7 4 0 0 2 2 :=
    Formula.allVS (Formula.imp permClause12Ant
      (exVN d (.exVS (Formula.conj [
        Formula.vSubset 0 3,
        Formula.allV (Formula.imp (.and (.vMem 0 1) (vNotInBound 0 1 d (by wr_omega))) (.vMem 0 0)),
        Formula.allV (Formula.imp
          (.and (.vMem 0 2) (.and (.neg (.vMem 0 1)) (vNotInBound 0 1 d (by wr_omega))))
          (.neg (.vMem 0 0))),
        Formula.allV (Formula.imp (.vMem 0 0)
          (Formula.allV (Formula.imp
            (.and (.vMem 0 3) (.and (vNotInBound 0 2 d (by wr_omega)) (Formula.vAdjInE 1 0 0)))
            (.vMem 0 0))))]))))
  have hpf : permittedPairFormula d =
      .exVS (Formula.conj (permStaticClauses1to11 ++ [c12, permClause13])) := rfl
  rw [hpf, Formula.encode, Formula.encodeBody, encodeBody_conj, List.flatMap_append]
  have hc12 : c12.encodeBody =
      [8, 12, 8, 8, 9, 8, 8] ++ permClause12Ant.encodeBody ++ [8] ++
      List.replicate d 10 ++ permPart2 ++ vNotInBoundWords 1 d ++
      permPart3 ++ vNotInBoundWords 1 d ++ permPart4 ++ vNotInBoundWords 2 d ++
      (Formula.vAdjInE 1 0 0 : Formula 7 4 2 0 4 2).encodeBody ++ [8, 5, 0, 0, 8, 7] := by
    dsimp only [c12]
    rw [Formula.allVS, Formula.imp, Formula.or]
    simp only [Formula.encodeBody]
    rw [encodeBody_exVN]
    simp only [Formula.encodeBody, encodeBody_conj, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [Formula.allV, Formula.allV, Formula.allV, Formula.allV,
        Formula.imp, Formula.imp, Formula.imp, Formula.imp,
        Formula.or, Formula.or, Formula.or, Formula.or]
    simp only [Formula.encodeBody]
    rw [encodeBody_vSubset_shift (0 + d), encodeBody_vAdjInE_shift (0 + d),
        encodeBody_vNotInBound (0 : Fin (0 + d + 1)) (by simp) 1 d (by wr_omega),
        encodeBody_vNotInBound (0 : Fin (0 + d + 1 + 1)) (by simp) 2 d (by wr_omega)]
    have h01 : ((0 : Fin (0 + d + 1)) : ℕ) = 0 := rfl
    have h02 : ((0 : Fin (0 + d + 1 + 1)) : ℕ) = 0 := rfl
    have hf0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hf1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hf2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hf3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h01, h02, hf0, hf1, hf2, hf3]
    unfold permPart2 permPart3 permPart4
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  unfold permPart1 permPart5
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc12,
    List.cons_append, List.nil_append, List.append_assoc]

/-- Total constant overhead in `(permittedPairFormula d).encode`. -/
def permStaticLen : ℕ :=
  permPart1.length + permPart2.length + permPart3.length + permPart4.length + permPart5.length

/-- Every word in `φ.encodeBody` is `< max 14 (max lv (max le (nv + ne + nV + nE + φ.qDepth)))`. -/
theorem encodeBody_word_lt {lv le : ℕ} :
    ∀ {nv ne nV nE : ℕ} (φ : Formula lv le nv ne nV nE),
      ∀ x ∈ φ.encodeBody, x < max 14 (max lv (max le (nv + ne + nV + nE + φ.qDepth)))
  | _, _, _, _, .vEq a b, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .eEq a b, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .inc a b, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .vLab c a, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .eLab c a, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .vMem a b, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .eMem a b, x, hx => by simp [Formula.encodeBody, Formula.qDepth] at hx ⊢; rcases hx with rfl | rfl | rfl <;> wr_omega
  | _, _, _, _, .bot, x, hx => by simp [Formula.encodeBody] at hx; subst hx; wr_omega
  | _, _, _, _, .neg φ, x, hx => by
    simp only [Formula.encodeBody, List.mem_cons] at hx
    rcases hx with rfl | hx
    · wr_omega
    · simpa [Formula.qDepth] using encodeBody_word_lt φ x hx
  | _, _, _, _, .and φ ψ, x, hx => by
    simp only [Formula.encodeBody, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · wr_omega
    · have := encodeBody_word_lt φ x hx; simp only [Formula.qDepth]; wr_omega
    · have := encodeBody_word_lt ψ x hx; simp only [Formula.qDepth]; wr_omega
  | _, _, _, _, .exV φ, x, hx => by
    simp only [Formula.encodeBody, List.mem_cons] at hx
    rcases hx with rfl | hx
    · wr_omega
    · have := encodeBody_word_lt φ x hx; simp only [Formula.qDepth]; wr_omega
  | _, _, _, _, .exE φ, x, hx => by
    simp only [Formula.encodeBody, List.mem_cons] at hx
    rcases hx with rfl | hx
    · wr_omega
    · have := encodeBody_word_lt φ x hx; simp only [Formula.qDepth]; wr_omega
  | _, _, _, _, .exVS φ, x, hx => by
    simp only [Formula.encodeBody, List.mem_cons] at hx
    rcases hx with rfl | hx
    · wr_omega
    · have := encodeBody_word_lt φ x hx; simp only [Formula.qDepth]; wr_omega
  | _, _, _, _, .exES φ, x, hx => by
    simp only [Formula.encodeBody, List.mem_cons] at hx
    rcases hx with rfl | hx
    · wr_omega
    · have := encodeBody_word_lt φ x hx; simp only [Formula.qDepth]; wr_omega

/-- Every word in the five fixed segments `permPart1..5` is `< 32`. -/
theorem permParts_lt_32 :
    (∀ x ∈ permPart1, x < 32) ∧ (∀ x ∈ permPart2, x < 32) ∧
    (∀ x ∈ permPart3, x < 32) ∧ (∀ x ∈ permPart4, x < 32) ∧ (∀ x ∈ permPart5, x < 32) := by
  have h11 : ∀ φ ∈ permStaticClauses1to11, ∀ x ∈ φ.encodeBody, x < 32 := by
    intro φ hφ x hx
    have hq : φ.qDepth ≤ 20 := by
      simp only [permStaticClauses1to11, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := encodeBody_word_lt φ x hx; wr_omega
  have ha : ∀ x ∈ permClause12Ant.encodeBody, x < 32 := fun x hx => by
    have hq : permClause12Ant.qDepth ≤ 20 := by decide
    have := encodeBody_word_lt permClause12Ant x hx; wr_omega
  have h13 : ∀ x ∈ permClause13.encodeBody, x < 32 := fun x hx => by
    have hq : permClause13.qDepth ≤ 20 := by decide
    have := encodeBody_word_lt permClause13 x hx; wr_omega
  have hs : ∀ x ∈ (Formula.vSubset 0 3 : Formula 7 4 0 0 4 2).encodeBody, x < 32 := fun x hx => by
    have hq : (Formula.vSubset 0 3 : Formula 7 4 0 0 4 2).qDepth ≤ 20 := by decide
    have := encodeBody_word_lt (Formula.vSubset 0 3 : Formula 7 4 0 0 4 2) x hx; wr_omega
  have hj : ∀ x ∈ (Formula.vAdjInE 1 0 0 : Formula 7 4 2 0 4 2).encodeBody, x < 32 := fun x hx => by
    have hq : (Formula.vAdjInE 1 0 0 : Formula 7 4 2 0 4 2).qDepth ≤ 20 := by decide
    have := encodeBody_word_lt (Formula.vAdjInE 1 0 0 : Formula 7 4 2 0 4 2) x hx; wr_omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [permPart1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hx
    rcases hx with (((h | ⟨φ, hφ, rfl | hx⟩) | h) | h) | rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
    · wr_omega
    · exact h11 φ hφ x hx
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
    · exact ha x h
    · wr_omega
  · intro x hx
    simp only [permPart2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl) | h) | h
    · wr_omega
    · wr_omega
    · exact hs x h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
  · intro x hx
    simp only [permPart3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
  · intro x hx
    simp only [permPart4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
  · intro x hx
    simp only [permPart5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((h | h) | h) | (rfl | rfl)
    · exact hj x h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
    · exact h13 x h
    · wr_omega
    · wr_omega

/-! ## Word-RAM procedures for dynamic segments and full `emitPermittedPair` -/

/-- Emit `d` copies of tag `10` at `[p, p + d)` and return `p + d`. -/
wram_def emitRep10 (p, d) {
  i := 0
  while i < d {
    mem[p + i] := 10
    i := i + 1
  }
  return p + d
}

def emitRep10Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, d, r) args =>
    ⌜args = [p, d] ∧ p + d < 2 ^ w ∧ 10 < 2 ^ w⌝ *
    Assn.free p (d + r) * $ ((25 * d + 20 : ℕ) : ℤ)
  post := fun (p, d, r) args v =>
    ⌜args = [p, d] ∧ v = p + d⌝ *
    Assn.list p (List.replicate d 10) * Assn.free (p + d) r

theorem emitRep10_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some emitRep10) :
    Meets w P f (emitRep10Spec w) := by
  sep_enter ⟨p, d, r⟩ with hfit hw10
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step
  have hinit : Assn.free p (d + r) =
      Assn.list p (List.replicate 0 10) * Assn.free (p + 0) ((d - 0) + r) := by
    simp
  sep_apply hinit
  sep_while (fun i : ℕ =>
      (⟨[p, d, i], i ≤ d, 25 * (d - i) + 12,
        [Assn.list p (List.replicate i 10), Assn.free (p + i) ((d - i) + r)]⟩ : SInv))
      (fun i => d - i) from 0 with i
  · have hsplit : Assn.free (p + i) ((d - i) + r) =
        ((p + i) ↦ 0) * Assn.free (p + (i + 1)) ((d - (i + 1)) + r) := by
      rw [show (d - i) + r = 1 + ((d - (i + 1)) + r) by wr_omega, Assn.free_add',
          show p + i + 1 = p + (i + 1) by wr_omega]
      simp [Assn.free]
    sep_apply hsplit
    sep_step
    have hmerge : Assn.list p (List.replicate i 10) * ((p + i) ↦ 10) =
        Assn.list p (List.replicate (i + 1) 10) := by
      rw [List.replicate_succ', Assn.list_append, List.length_replicate, Assn.list_singleton]
    sep_apply hmerge
    sep_step
  · have hid : i = d := by wr_omega
    subst hid
    simp only [Nat.sub_self, Nat.zero_add]
    sep_run

/-- Emit `vNotInBoundWords base d` (`5 * d + 2` words) at `[p, p + 5 * d + 2)` and return
`p + 5 * d + 2`. -/
wram_def emitNotInBound (p, base, d) {
  cur := p
  i := 0
  while i < d {
    mem[cur] := 9
    mem[cur + 1] := 8
    mem[cur + 2] := 0
    mem[cur + 3] := 0
    mem[cur + 4] := base + i
    cur := cur + 5
    i := i + 1
  }
  mem[cur] := 8
  mem[cur + 1] := 7
  return cur + 2
}

def emitNotInBoundSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, base, d, r) args =>
    ⌜args = [p, base, d] ∧ p + (5 * d + 2) < 2 ^ w ∧ base + d < 2 ^ w ∧ 10 < 2 ^ w⌝ *
    Assn.free p ((5 * d + 2) + r) * $ ((60 * d + 40 : ℕ) : ℤ)
  post := fun (p, base, d, r) args v =>
    ⌜args = [p, base, d] ∧ v = p + (5 * d + 2)⌝ *
    Assn.list p (vNotInBoundWords base d) * Assn.free (p + (5 * d + 2)) r

theorem emitNotInBound_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some emitNotInBound) :
    Meets w P f (emitNotInBoundSpec w) := by
  sep_enter ⟨p, base, d, r⟩ with hfit hbfit hw10
  sep_step
  sep_step
  let pref (k : ℕ) : List ℕ := (List.range k).flatMap fun j => [9, 8, 0, 0, base + j]
  have hplen : ∀ k, (pref k).length = 5 * k := fun k => by
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [pref, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
      simp [ih]; wr_omega
  have hinit : Assn.free p ((5 * d + 2) + r) =
      Assn.list p (pref 0) * Assn.free (p + 5 * 0) ((5 * (d - 0) + 2) + r) := by
    simp [pref]
  sep_apply hinit
  sep_while (fun i : ℕ =>
      (⟨[p, base, d, p + 5 * i, i], i ≤ d, 60 * (d - i) + 30,
        [Assn.list p (pref i), Assn.free (p + 5 * i) ((5 * (d - i) + 2) + r)]⟩ : SInv))
      (fun i => d - i) from 0 with i
  · have hsplit : Assn.free (p + 5 * i) ((5 * (d - i) + 2) + r) =
        ((p + 5 * i) ↦ 0) * ((p + 5 * i + 1) ↦ 0) * ((p + 5 * i + 2) ↦ 0) *
        ((p + 5 * i + 3) ↦ 0) * ((p + 5 * i + 4) ↦ 0) *
        Assn.free (p + 5 * (i + 1)) ((5 * (d - (i + 1)) + 2) + r) := by
      rw [show (5 * (d - i) + 2) + r = 5 + ((5 * (d - (i + 1)) + 2) + r) by wr_omega, Assn.free_add',
          show p + 5 * i + 5 = p + 5 * (i + 1) by wr_omega]
      simp [Assn.free, Assn.list_cons, mul_assoc, Nat.add_assoc]
    sep_apply hsplit
    sep_step; sep_step; sep_step; sep_step; sep_step
    have hmerge : Assn.list p (pref i) * ((p + 5 * i) ↦ 9) * ((p + 5 * i + 1) ↦ 8) *
        ((p + 5 * i + 2) ↦ 0) * ((p + 5 * i + 3) ↦ 0) * ((p + 5 * i + 4) ↦ base + i) =
        Assn.list p (pref (i + 1)) := by
      have hpref_succ : pref (i + 1) = pref i ++ [9, 8, 0, 0, base + i] := by
        simp [pref, List.range_succ, List.flatMap_append]
      rw [hpref_succ, Assn.list_append, hplen i]
      simp [Assn.list_cons, mul_assoc, Nat.add_assoc]
    sep_apply hmerge
    sep_step; sep_step
  · have hid : i = d := by wr_omega
    rw [hid]
    have htail : Assn.free (p + 5 * d) ((5 * (d - d) + 2) + r) =
        ((p + 5 * d) ↦ 0) * ((p + 5 * d + 1) ↦ 0) * Assn.free (p + (5 * d + 2)) r := by
      rw [show (5 * (d - d) + 2) + r = 2 + r by wr_omega, Assn.free_add',
          show p + 5 * d + 2 = p + (5 * d + 2) by wr_omega]
      simp [Assn.free, Assn.list_cons, mul_assoc]
    sep_apply htail
    sep_step; sep_step
    have hmerge : Assn.list p (pref d) * ((p + 5 * d) ↦ 8) * ((p + 5 * d + 1) ↦ 7) =
        Assn.list p (vNotInBoundWords base d) := by
      have hv_eq : vNotInBoundWords base d = pref d ++ [8, 7] := rfl
      rw [hv_eq, Assn.list_append, hplen d]
      simp [Assn.list_cons, mul_assoc]
    sep_apply hmerge
    sep_run

/-- Full runtime emitter for `(permittedPairFormula d).encode`: takes `[p, d]`, writes
`(permittedPairFormula d).encode` starting at `p`, and returns `p + (permittedPairFormula d).encode.length`. -/
wram_def emitPermittedPair (p1 p2 p3 p4 p5 rep10 nib : ℕ) (p, d) {
  q := p1(p)
  q := rep10(q, d)
  q := p2(q)
  q := nib(q, 1, d)
  q := p3(q)
  q := nib(q, 1, d)
  q := p4(q)
  q := nib(q, 2, d)
  q := p5(q)
  return q
}

/-- Time budget of `emitPermittedPair` (`O(d + 1)`). -/
def emitPermittedPairCost (d : ℕ) : ℕ :=
  10 * permStaticLen + 250 * d + 300

/-- Specification of `emitPermittedPair`: writes `(permittedPairFormula d).encode` at `p` in
`emitPermittedPairCost d` steps. -/
def emitPermittedPairSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, d, r) args =>
    ⌜args = [p, d] ∧ p + (permittedPairFormula d).encode.length < 2 ^ w ∧
      d + 2 < 2 ^ w ∧ 32 < 2 ^ w⌝ *
    Assn.free p ((permittedPairFormula d).encode.length + r) *
    $ ((emitPermittedPairCost d : ℕ) : ℤ)
  post := fun (p, d, r) args v =>
    ⌜args = [p, d] ∧ v = p + (permittedPairFormula d).encode.length⌝ *
    Assn.list p (permittedPairFormula d).encode *
    Assn.free (p + (permittedPairFormula d).encode.length) r

/-- Abstract helper proving `emitPermittedPair` over opaque segment lists `s1..s5` so the
symbolic executor never unfolds the constant AST lists. -/
private theorem emitPermittedPair_meets_aux {w : ℕ} {P : Program} {f p1 p2 p3 p4 p5 rep10 nib : ℕ}
    (s1 s2 s3 s4 s5 : List ℕ)
    (hs1 : ∀ x ∈ s1, x < 32) (hs2 : ∀ x ∈ s2, x < 32) (hs3 : ∀ x ∈ s3, x < 32)
    (hs4 : ∀ x ∈ s4, x < 32) (hs5 : ∀ x ∈ s5, x < 32)
    (hp : P.procs[f]? = some (emitPermittedPair p1 p2 p3 p4 p5 rep10 nib))
    (h1 : Meets w P p1 (emitConstSpec w s1))
    (h2 : Meets w P p2 (emitConstSpec w s2))
    (h3 : Meets w P p3 (emitConstSpec w s3))
    (h4 : Meets w P p4 (emitConstSpec w s4))
    (h5 : Meets w P p5 (emitConstSpec w s5))
    (hr : Meets w P rep10 (emitRep10Spec w))
    (hn : Meets w P nib (emitNotInBoundSpec w)) :
    let out (d : ℕ) :=
      s1 ++ List.replicate d 10 ++ s2 ++ vNotInBoundWords 1 d ++
      s3 ++ vNotInBoundWords 1 d ++ s4 ++ vNotInBoundWords 2 d ++ s5
    let slen := s1.length + s2.length + s3.length + s4.length + s5.length
    Meets w P f
      { pre := fun (p, d, r) args =>
          ⌜args = [p, d] ∧ p + (out d).length < 2 ^ w ∧ d + 2 < 2 ^ w ∧ 32 < 2 ^ w⌝ *
          Assn.free p ((out d).length + r) * $ ((10 * slen + 250 * d + 300 : ℕ) : ℤ)
        post := fun (p, d, r) args v =>
          ⌜args = [p, d] ∧ v = p + (out d).length⌝ *
          Assn.list p (out d) * Assn.free (p + (out d).length) r } := by
  intro out slen
  sep_enter ⟨p, d, r⟩ with hfit hdfit hw32
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw10 : 10 < 2 ^ w := by wr_omega
  have hlt1 : ∀ x ∈ s1, x < 2 ^ w := fun x hx => lt_trans (hs1 x hx) hw32
  have hlt2 : ∀ x ∈ s2, x < 2 ^ w := fun x hx => lt_trans (hs2 x hx) hw32
  have hlt3 : ∀ x ∈ s3, x < 2 ^ w := fun x hx => lt_trans (hs3 x hx) hw32
  have hlt4 : ∀ x ∈ s4, x < 2 ^ w := fun x hx => lt_trans (hs4 x hx) hw32
  have hlt5 : ∀ x ∈ s5, x < 2 ^ w := fun x hx => lt_trans (hs5 x hx) hw32
  have hout_len : (out d).length = slen + 16 * d + 6 := by
    simp only [out, slen, List.length_append, List.length_replicate, vNotInBoundWords_length]
    wr_omega
  rw [hout_len] at hfit
  have hL : (out d).length + r =
      s1.length + (d + (s2.length + ((5 * d + 2) + (s3.length + ((5 * d + 2) +
        (s4.length + ((5 * d + 2) + (s5.length + r)))))))) := by
    rw [hout_len]; simp only [slen]; wr_omega
  rw [hL]
  dsimp only [slen] at hfit
  sep_step from (p, d + (s2.length + ((5 * d + 2) + (s3.length +
    ((5 * d + 2) + (s4.length + ((5 * d + 2) + (s5.length + r))))))))
  sep_step from (p + s1.length, d, s2.length + ((5 * d + 2) + (s3.length +
    ((5 * d + 2) + (s4.length + ((5 * d + 2) + (s5.length + r)))))))
  sep_step from (p + s1.length + d, (5 * d + 2) + (s3.length +
    ((5 * d + 2) + (s4.length + ((5 * d + 2) + (s5.length + r))))))
  sep_step from (p + s1.length + d + s2.length, 1, d, s3.length +
    ((5 * d + 2) + (s4.length + ((5 * d + 2) + (s5.length + r)))))
  sep_step from (p + s1.length + d + s2.length + (5 * d + 2),
    (5 * d + 2) + (s4.length + ((5 * d + 2) + (s5.length + r))))
  sep_step from (p + s1.length + d + s2.length + (5 * d + 2) + s3.length,
    1, d, s4.length + ((5 * d + 2) + (s5.length + r)))
  sep_step from (p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2),
    (5 * d + 2) + (s5.length + r))
  sep_step from (p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2) + s4.length,
    2, d, s5.length + r)
  sep_step from (p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2) +
    s4.length + (5 * d + 2), r)
  have hmerge :
      Assn.list p s1 *
      Assn.list (p + s1.length) (List.replicate d 10) *
      Assn.list (p + s1.length + d) s2 *
      Assn.list (p + s1.length + d + s2.length) (vNotInBoundWords 1 d) *
      Assn.list (p + s1.length + d + s2.length + (5 * d + 2)) s3 *
      Assn.list (p + s1.length + d + s2.length + (5 * d + 2) + s3.length) (vNotInBoundWords 1 d) *
      Assn.list (p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2)) s4 *
      Assn.list (p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2) + s4.length)
        (vNotInBoundWords 2 d) *
      Assn.list (p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2) +
        s4.length + (5 * d + 2)) s5 =
      Assn.list p (out d) := by
    simp only [out, Assn.list_append, List.length_append, List.length_replicate,
      vNotInBoundWords_length, Nat.add_assoc]
  sep_apply hmerge
  have hfinal_eq : p + s1.length + d + s2.length + (5 * d + 2) + s3.length + (5 * d + 2) +
      s4.length + (5 * d + 2) + s5.length = p + (out d).length := by
    rw [hout_len]; simp only [slen]; wr_omega
  rw [hfinal_eq]
  sep_run

theorem emitPermittedPair_meets {w : ℕ} {P : Program} {f p1 p2 p3 p4 p5 rep10 nib : ℕ}
    (hp : P.procs[f]? = some (emitPermittedPair p1 p2 p3 p4 p5 rep10 nib))
    (h1 : Meets w P p1 (emitConstSpec w permPart1))
    (h2 : Meets w P p2 (emitConstSpec w permPart2))
    (h3 : Meets w P p3 (emitConstSpec w permPart3))
    (h4 : Meets w P p4 (emitConstSpec w permPart4))
    (h5 : Meets w P p5 (emitConstSpec w permPart5))
    (hr : Meets w P rep10 (emitRep10Spec w))
    (hn : Meets w P nib (emitNotInBoundSpec w)) :
    Meets w P f (emitPermittedPairSpec w) := by
  have hlt := permParts_lt_32
  have haux := emitPermittedPair_meets_aux permPart1 permPart2 permPart3 permPart4 permPart5
    hlt.1 hlt.2.1 hlt.2.2.1 hlt.2.2.2.1 hlt.2.2.2.2 hp h1 h2 h3 h4 h5 hr hn
  exact haux.conseq
    (fun ⟨p, d, r⟩ args => by
      simp only [emitPermittedPairSpec, emitPermittedPairCost, permStaticLen,
        permittedPairFormula_encode_eq d]
      exact Assn.le_mul_gc _)
    (fun ⟨p, d, r⟩ args v => by
      simp only [emitPermittedPairSpec, permittedPairFormula_encode_eq d]
      exact Assn.le_mul_gc _)

/-- Linkable deterministic module for emitting `(permittedPairFormula d).encode` at run time. -/
def permittedEmitMod : Module String :=
  ⟨[("emitPermittedPair", fun idx =>
      emitPermittedPair (idx "permP1") (idx "permP2") (idx "permP3") (idx "permP4")
        (idx "permP5") (idx "emitRep10") (idx "emitNotInBound")),
    ("permP1", fun _ => emitConstProc permPart1),
    ("permP2", fun _ => emitConstProc permPart2),
    ("permP3", fun _ => emitConstProc permPart3),
    ("permP4", fun _ => emitConstProc permPart4),
    ("permP5", fun _ => emitConstProc permPart5),
    ("emitRep10", fun _ => emitRep10),
    ("emitNotInBound", fun _ => emitNotInBound)]⟩

theorem permittedEmitMod_noRand : permittedEmitMod.NoRand := by
  intro q hq idx
  simp only [permittedEmitMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [emitPermittedPair, Stmt.NoRand]
  · exact emitConstProc_noRand permPart1
  · exact emitConstProc_noRand permPart2
  · exact emitConstProc_noRand permPart3
  · exact emitConstProc_noRand permPart4
  · exact emitConstProc_noRand permPart5
  · simp [emitRep10, Stmt.NoRand]
  · simp [emitNotInBound, Stmt.NoRand]

theorem permittedEmitMod_names_nodup : permittedEmitMod.names.Nodup := by
  change (["emitPermittedPair", "permP1", "permP2", "permP3", "permP4", "permP5",
    "emitRep10", "emitNotInBound"] : List String).Nodup
  decide

theorem permittedEmitMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : permittedEmitMod.Placed P idx) :
    Meets w P (idx "emitPermittedPair") (emitPermittedPairSpec w) := by
  have hp := hpl.get (n := "emitPermittedPair") (b := fun j =>
    emitPermittedPair (j "permP1") (j "permP2") (j "permP3") (j "permP4")
      (j "permP5") (j "emitRep10") (j "emitNotInBound")) (by simp [permittedEmitMod])
  have h1 := emitConstProc_meets (w := w) permPart1
    (hpl.get (n := "permP1") (b := fun _ => emitConstProc permPart1) (by simp [permittedEmitMod]))
  have h2 := emitConstProc_meets (w := w) permPart2
    (hpl.get (n := "permP2") (b := fun _ => emitConstProc permPart2) (by simp [permittedEmitMod]))
  have h3 := emitConstProc_meets (w := w) permPart3
    (hpl.get (n := "permP3") (b := fun _ => emitConstProc permPart3) (by simp [permittedEmitMod]))
  have h4 := emitConstProc_meets (w := w) permPart4
    (hpl.get (n := "permP4") (b := fun _ => emitConstProc permPart4) (by simp [permittedEmitMod]))
  have h5 := emitConstProc_meets (w := w) permPart5
    (hpl.get (n := "permP5") (b := fun _ => emitConstProc permPart5) (by simp [permittedEmitMod]))
  have hr := emitRep10_meets (w := w)
    (hpl.get (n := "emitRep10") (b := fun _ => emitRep10) (by simp [permittedEmitMod]))
  have hn := emitNotInBound_meets (w := w)
    (hpl.get (n := "emitNotInBound") (b := fun _ => emitNotInBound) (by simp [permittedEmitMod]))
  exact emitPermittedPair_meets hp h1 h2 h3 h4 h5 hr hn

end MinorDecomp
