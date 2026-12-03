module

public import MinorDecomp.Rim.SquareDyn
public import MinorDecomp.Rim.PermittedEmit
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module

/-!
# Runtime Word-RAM formula emitter for `squareGridDynFormula p`

This file provides a single deterministic `Module String` `squareEmitMod` (independent of `d`, `b`,
and `p`) that computes `(squareGridDynFormula p).encode` in memory at run time from `p`.

To avoid manual tag lists and keep compilation fast, we define a small template language `EmitAtom`
with a generic verified Word-RAM emitter `emitSubstProc` (`emitSubstSpec`, `emitSubstProc_meets`)
proved once by induction on `tpl : List EmitAtom`, and a compiler `compileDynVS` turning any
`Dyn.MSO2Formula 1` into a `List EmitAtom` with exact semantic preservation `eval_compileDynVS`.

Main results:
* `squareGridDynFormula_encode_length_le`: explicit polynomial bound `≤ squareEmitSpace p`
  (degree 4 in `hParam p`, hence degree 8 in `p`).
* `emitSquareGridDyn_meets`: verifies `emitSquareGridDyn` writing
  `(squareGridDynFormula p).encode` at `ptr` in `O(p^8)` time and space.
* `squareEmitMod_meets`: module-level theorem for `squareEmitMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep MinorDecomp.Mso MinorDecomp.Dyn

namespace MinorDecomp

/-! ## Parameterized template emitter (`EmitAtom`, `emitSubstProc`, `compileDynVS`) -/

/-- One word emitted by a parameterized template procedure taking `[p, a, b, c]`. -/
inductive EmitAtom where
  | lit (v : ℕ)
  | aAdd (k : ℕ)
  | bAdd (k : ℕ)
  | cAdd (k : ℕ)

/-- Evaluate an `EmitAtom` on runtime parameters `(a, b, c)`. -/
def EmitAtom.eval (a b c : ℕ) : EmitAtom → ℕ
  | .lit v => v
  | .aAdd k => a + k
  | .bAdd k => b + k
  | .cAdd k => c + k

/-- Constant appearing inside an `EmitAtom`. -/
def EmitAtom.constVal : EmitAtom → ℕ
  | .lit v => v
  | .aAdd k => k
  | .bAdd k => k
  | .cAdd k => k

/-- Expression computing an `EmitAtom` from registers `1, 2, 3` (`a, b, c`). -/
def EmitAtom.toExpr : EmitAtom → Expr
  | .lit v => .const v
  | .aAdd k => .bin .add (.reg 1) (.const k)
  | .bAdd k => .bin .add (.reg 2) (.const k)
  | .cAdd k => .bin .add (.reg 3) (.const k)

/-- Exact step count of emitting one `EmitAtom` in `emitSubstLoop`. -/
def EmitAtom.stepCost (at_ : EmitAtom) : ℕ :=
  at_.toExpr.size + 8

/-- Exact step count of `emitSubstLoop tpl`. -/
def emitSubstLoopCost : List EmitAtom → ℕ
  | [] => 1
  | a :: tl => a.stepCost + emitSubstLoopCost tl

theorem emitSubstLoopCost_le (tpl : List EmitAtom) :
    emitSubstLoopCost tpl ≤ 11 * tpl.length + 1 := by
  induction tpl with
  | nil => simp [emitSubstLoopCost]
  | cons a tl ih =>
    have ha : a.stepCost ≤ 11 := by cases a <;> simp [EmitAtom.stepCost, EmitAtom.toExpr, Expr.size]
    simp only [emitSubstLoopCost, List.length_cons]
    wr_omega

/-- Statement sequence writing `tpl.map (EmitAtom.eval a b c)` starting at `reg 0`. -/
def emitSubstLoop : List EmitAtom → Stmt
  | [] => .nop
  | a :: tl =>
    .seq (.store (.reg 0) a.toExpr)
      (.seq (.assign 0 (.bin .add (.reg 0) (.const 1)))
        (emitSubstLoop tl))

/-- Procedure taking `[p, a, b, c]`, writing `tpl.map (EmitAtom.eval a b c)` at
`[p, p + tpl.length)`, and returning `p + tpl.length`. -/
def emitSubstProc (tpl : List EmitAtom) : Stmt :=
  .seq (emitSubstLoop tpl) (.ret (.reg 0))

theorem emitSubstLoop_noRand : ∀ tpl : List EmitAtom, (emitSubstLoop tpl).NoRand
  | [] => trivial
  | _ :: tl => ⟨trivial, ⟨trivial, emitSubstLoop_noRand tl⟩⟩

theorem emitSubstProc_noRand (tpl : List EmitAtom) : (emitSubstProc tpl).NoRand :=
  ⟨emitSubstLoop_noRand tpl, trivial⟩

/-- Specification of `emitSubstProc tpl`. -/
def emitSubstSpec (w : ℕ) (tpl : List EmitAtom) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, a, b, c, r) args =>
    ⌜args = [p, a, b, c] ∧ p + tpl.length < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ x ∈ tpl, x.eval a b c < 2 ^ w ∧ x.constVal < 2 ^ w)⌝ *
    Assn.free p (tpl.length + r) * $ ((11 * tpl.length + 5 : ℕ) : ℤ)
  post := fun (p, a, b, c, r) args v =>
    ⌜args = [p, a, b, c] ∧ v = p + tpl.length⌝ *
    Assn.list p (tpl.map (EmitAtom.eval a b c)) * Assn.free (p + tpl.length) r

private theorem emitAtom_evalsTo {w a b c : ℕ} {ρ : Regs} {H : Assn}
    (h1 : ρ 1 = a) (h2 : ρ 2 = b) (h3 : ρ 3 = c) (x : EmitAtom)
    (heval : x.eval a b c < 2 ^ w) (hconst : x.constVal < 2 ^ w) :
    EvalsTo w ρ H x.toExpr (x.eval a b c) := by
  cases x with
  | lit v => exact EvalsTo.const heval
  | aAdd k => exact EvalsTo.bin (h1 ▸ EvalsTo.reg 1) (EvalsTo.const hconst) heval
  | bAdd k => exact EvalsTo.bin (h2 ▸ EvalsTo.reg 2) (EvalsTo.const hconst) heval
  | cAdd k => exact EvalsTo.bin (h3 ▸ EvalsTo.reg 3) (EvalsTo.const hconst) heval

private theorem emitSubstLoop_tri {w : ℕ} {P : Program} :
    ∀ (tpl : List EmitAtom) (p a b c r : ℕ) (ρ : Regs) (cr : ℤ),
      ρ 0 = p → ρ 1 = a → ρ 2 = b → ρ 3 = c →
      p + tpl.length < 2 ^ w → 1 < 2 ^ w →
      (∀ x ∈ tpl, x.eval a b c < 2 ^ w ∧ x.constVal < 2 ^ w) →
      Tri w P
        (fun ρ' => ⌜ρ' = ρ⌝ * $ (cr + (emitSubstLoopCost tpl : ℕ)) * Assn.free p (tpl.length + r))
        (emitSubstLoop tpl)
        (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ 0 (p + tpl.length)⌝ * $ cr *
          (Assn.list p (tpl.map (EmitAtom.eval a b c)) * Assn.free (p + tpl.length) r))
  | [], p, a, b, c, r, ρ, cr, hρ0, _, _, _, _, _, _ => by
    have hupd : Function.update ρ 0 p = ρ := by
      funext k; by_cases hk : k = 0 <;> simp [hk, hρ0]
    refine (Tri.nop (w := w) (p := P) (ρ := ρ) (c := cr + 1) (H := Assn.free p r)).mono_pre
      (fun _ => ?_) |>.mono_post (fun _ _ => ?_)
    · simp only [emitSubstLoopCost, List.length_nil, Nat.zero_add, Nat.cast_one]
      exact le_rfl
    · simp only [List.length_nil, List.map_nil, Nat.add_zero, Assn.list_nil, one_mul, hupd,
        add_sub_cancel_right]
      exact le_rfl
  | x :: tl, p, a, b, c, r, ρ, cr, hρ0, hρ1, hρ2, hρ3, hfit, hw1, hwords => by
    have hx := hwords x (List.mem_cons_self ..)
    have htl := fun y hy => hwords y (List.mem_cons_of_mem x hy)
    have hfit_tl : (p + 1) + tl.length < 2 ^ w := by simp at hfit ⊢; wr_omega
    have hp1_lt : p + 1 < 2 ^ w := by simp at hfit; wr_omega
    have hfree_split : Assn.free p ((x :: tl).length + r) =
        (p ↦ 0) * Assn.free (p + 1) (tl.length + r) := by
      rw [show (x :: tl).length + r = 1 + (tl.length + r) by simp; wr_omega, Assn.free_add']
      simp [Assn.free]
    let m := emitSubstLoopCost tl
    have hst := Tri.store (w := w) (p := P) (ρ := ρ)
      (c := cr + (m + x.toExpr.size + 7 : ℕ))
      (H := Assn.free (p + 1) (tl.length + r)) (a := .reg 0) (e := x.toExpr)
      (x := p) (v₀ := 0) (v := x.eval a b c)
      (hρ0 ▸ EvalsTo.reg 0) (emitAtom_evalsTo hρ1 hρ2 hρ3 x hx.1 hx.2)
    have hasg := Tri.assign (w := w) (p := P) (ρ := ρ)
      (c := cr + (m + 4 : ℕ))
      (H := (p ↦ x.eval a b c) * Assn.free (p + 1) (tl.length + r))
      (r := 0) (e := .bin .add (.reg 0) (.const 1)) (v := p + 1)
      (EvalsTo.bin (hρ0 ▸ EvalsTo.reg 0) (EvalsTo.const hw1) hp1_lt)
    have hih := (emitSubstLoop_tri (P := P) tl (p + 1) a b c r (Function.update ρ 0 (p + 1)) cr
      (by simp) (by simp [hρ1]) (by simp [hρ2]) (by simp [hρ3]) hfit_tl hw1 htl).frame
      (p ↦ x.eval a b c)
    have h23 : Tri w P
        (fun ρ' => ⌜ρ' = ρ⌝ * $ (cr + (m + 5 : ℕ)) *
          ((p ↦ x.eval a b c) * Assn.free (p + 1) (tl.length + r)))
        (.seq (.assign 0 (.bin .add (.reg 0) (.const 1))) (emitSubstLoop tl))
        (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ 0 (p + (x :: tl).length)⌝ * $ cr *
          (Assn.list p ((x :: tl).map (EmitAtom.eval a b c)) * Assn.free (p + (x :: tl).length) r)) := by
      refine (Tri.seq_normal (R := fun ρ' =>
          ⌜ρ' = Function.update ρ 0 (p + 1)⌝ * $ (cr + (m : ℕ)) *
          ((p ↦ x.eval a b c) * Assn.free (p + 1) (tl.length + r)))
        (hasg.mono_post (fun o ρ' => ?_))
        ((hih.mono_pre (fun ρ' => le_of_eq (by ac_rfl))).mono_post (fun o ρ' => ?_))).mono_pre
        (fun ρ' => ?_)
      · have hsub : cr + (m + 4 : ℕ) - ((Expr.bin .add (.reg 0) (.const 1)).size + 1) =
            cr + (m : ℕ) := by simp [Expr.size]; wr_omega
        rw [hsub, Assn.pure_and]; exact le_of_eq (by ac_rfl)
      · have hupd2 : Function.update (Function.update ρ 0 (p + 1)) 0 (p + 1 + tl.length) =
            Function.update ρ 0 (p + (x :: tl).length) := by
          rw [Function.update_idem]; congr 1; simp; wr_omega
        have hlen : p + 1 + tl.length = p + (x :: tl).length := by simp; wr_omega
        rw [hupd2, hlen, List.map_cons, Assn.list_cons]
        exact le_of_eq (by ac_rfl)
      · have hcred : $ (cr + (m + 5 : ℕ)) = $ (1 : ℤ) * $ (cr + (m + 4 : ℕ)) := by
          rw [← Assn.credits_add]; congr 1; wr_omega
        rw [hcred]; exact le_of_eq (by ac_rfl)
    refine (Tri.seq_normal
      (R := fun ρ' => ⌜ρ' = ρ⌝ * $ (cr + (m + 5 : ℕ)) *
        ((p ↦ x.eval a b c) * Assn.free (p + 1) (tl.length + r)))
      (hst.mono_post (fun o ρ' => ?_)) h23).mono_pre (fun ρ' => ?_)
    · have hsub : cr + (m + x.toExpr.size + 7 : ℕ) - ((Expr.reg 0).size + x.toExpr.size + 1) =
          cr + (m + 5 : ℕ) := by simp [Expr.size]; wr_omega
      rw [hsub, Assn.pure_and]; exact le_of_eq (by ac_rfl)
    · rw [hfree_split]
      have hcred : $ (cr + (emitSubstLoopCost (x :: tl) : ℕ)) =
          $ (1 : ℤ) * $ (cr + (m + x.toExpr.size + 7 : ℕ)) := by
        rw [← Assn.credits_add]; congr 1
        simp only [emitSubstLoopCost, EmitAtom.stepCost, m]; push_cast; wr_omega
      rw [hcred]; exact le_of_eq (by ac_rfl)

/-- `emitSubstProc tpl` meets `emitSubstSpec w tpl`. -/
theorem emitSubstProc_meets {w : ℕ} {P : Program} {f : ℕ} (tpl : List EmitAtom)
    (hp : P.procs[f]? = some (emitSubstProc tpl)) :
    Meets w P f (emitSubstSpec w tpl) := by
  refine ⟨emitSubstProc tpl, hp, fun ⟨p, a, b, c, r⟩ args => ?_⟩
  refine (Tri.pure_pre
    (φ := args = [p, a, b, c] ∧ p + tpl.length < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ x ∈ tpl, x.eval a b c < 2 ^ w ∧ x.constVal < 2 ^ w))
    (P := fun ρ => ⌜ρ = argRegs args⌝ * Assn.free p (tpl.length + r) * $ ((11 * tpl.length + 5 : ℕ) : ℤ))
    fun ⟨harg, hfit, hw1, hwords⟩ => ?_).mono_pre
    (fun ρ => by simp only [emitSubstSpec]; exact le_of_eq (by ac_rfl))
  subst harg
  have hcost_le := emitSubstLoopCost_le tpl
  let slack : ℤ := (11 * tpl.length + 2 : ℕ) - (emitSubstLoopCost tpl : ℕ)
  have hslack : 0 ≤ slack := by dsimp [slack]; wr_omega
  refine (Tri.seq_normal
      (R := fun ρ' => ⌜ρ' = Function.update (argRegs [p, a, b, c]) 0 (p + tpl.length)⌝ *
        $ (slack + 2) * (Assn.list p (tpl.map (EmitAtom.eval a b c)) * Assn.free (p + tpl.length) r))
      ((emitSubstLoop_tri (P := P) tpl p a b c r (argRegs [p, a, b, c]) (slack + 2)
        rfl rfl rfl rfl hfit hw1 hwords).mono_post
        (fun o ρ' => by rw [Assn.pure_and]; exact le_of_eq (by ac_rfl)))
      (Tri.ret (w := w) (p := P) (ρ := Function.update (argRegs [p, a, b, c]) 0 (p + tpl.length))
        (c := slack + 2) (H := Assn.list p (tpl.map (EmitAtom.eval a b c)) * Assn.free (p + tpl.length) r)
        (e := .reg 0) (v := p + tpl.length)
        (Function.update_self 0 (p + tpl.length) (argRegs [p, a, b, c]) ▸ EvalsTo.reg 0))).conseq
    (fun ρ' => ?_) (fun o ρ' => ?_)
  · have hcred : $ ((11 * tpl.length + 5 : ℕ) : ℤ) =
        $ (1 : ℤ) * $ ((slack + 2) + (emitSubstLoopCost tpl : ℕ)) := by
      rw [← Assn.credits_add]; congr 1; dsimp [slack]; wr_omega
    rw [hcred]; exact Assn.le_mul_gc _ |> le_trans (le_of_eq (by ac_rfl))
  · simp only [Expr.size, Nat.cast_add, Nat.cast_one, show slack + 2 - (1 + 1) = slack by wr_omega,
      emitSubstSpec]
    rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
    rw [ho]
    have hgc : $ slack ≤ Assn.gc := Assn.noDebt_credits hslack
    refine le_trans (le_of_eq (by ac_rfl))
      (Assn.mul_le_mul_of_le (P := Assn.list p (tpl.map (EmitAtom.eval a b c)) * Assn.free (p + tpl.length) r)
        (Q := $ slack) ?_ hgc)
    rw [mul_assoc]
    exact Assn.le_pure_mul (by simp [Outcome.value]) le_rfl

/-! ## Compiler `compileDynVS` from `Dyn.MSO2Formula 1` to `List EmitAtom` -/

/-- Rename vertex-set variables in a `Dyn.MSO2Formula`. -/
def dynMapVS {numColors : ℕ} (f : ℕ → ℕ) : MSO2Formula numColors → MSO2Formula numColors
  | .bot => .bot
  | .vEq x y => .vEq x y
  | .eEq e₁ e₂ => .eEq e₁ e₂
  | .inc x e => .inc x e
  | .vMem x X => .vMem x (f X)
  | .eMem e Y => .eMem e Y
  | .col c x => .col c x
  | .neg φ => .neg (dynMapVS f φ)
  | .and φ₁ φ₂ => .and (dynMapVS f φ₁) (dynMapVS f φ₂)
  | .existsV x φ => .existsV x (dynMapVS f φ)
  | .existsE e φ => .existsE e (dynMapVS f φ)
  | .existsVS X φ => .existsVS (f X) (dynMapVS f φ)
  | .existsES Y φ => .existsES Y (dynMapVS f φ)

/-- Compile a `Dyn.MSO2Formula 1` into a `List EmitAtom` substituting vertex-set names via `fVS`. -/
def compileDynVS (fVS : ℕ → EmitAtom) : MSO2Formula 1 → List EmitAtom
  | .bot => [.lit 0]
  | .vEq x y => [.lit 1, .lit x, .lit y]
  | .eEq e₁ e₂ => [.lit 2, .lit e₁, .lit e₂]
  | .inc x e => [.lit 3, .lit x, .lit e]
  | .vMem x X => [.lit 4, .lit x, fVS X]
  | .eMem e Y => [.lit 5, .lit e, .lit Y]
  | .col c x => [.lit 6, .lit c.1, .lit x]
  | .neg φ => .lit 7 :: compileDynVS fVS φ
  | .and φ₁ φ₂ => .lit 8 :: (compileDynVS fVS φ₁ ++ compileDynVS fVS φ₂)
  | .existsV x φ => .lit 9 :: .lit x :: compileDynVS fVS φ
  | .existsE e φ => .lit 10 :: .lit e :: compileDynVS fVS φ
  | .existsVS X φ => .lit 11 :: fVS X :: compileDynVS fVS φ
  | .existsES Y φ => .lit 12 :: .lit Y :: compileDynVS fVS φ

theorem eval_compileDynVS (fVS : ℕ → EmitAtom) (a b c : ℕ) :
    ∀ φ : MSO2Formula 1,
      (compileDynVS fVS φ).map (EmitAtom.eval a b c) =
        (dynMapVS (fun X => (fVS X).eval a b c) φ).encode
  | .bot => rfl
  | .vEq _ _ => rfl
  | .eEq _ _ => rfl
  | .inc _ _ => rfl
  | .vMem _ _ => rfl
  | .eMem _ _ => rfl
  | .col _ _ => rfl
  | .neg φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .and φ₁ φ₂ => by
    simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ₁,
      eval_compileDynVS fVS a b c φ₂]
  | .existsV _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .existsE _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .existsVS _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .existsES _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]

end MinorDecomp
