/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Folio.FolioApexCodeEval
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Data.Nat.Size

/-!
# Constant Evaluator Entry (`bandConstSpec`) for Lemma 10.7

Provides `exists_bandConst_of_computable`, implementing the `constEntry` (`bandConstSpec w D T_D`,
`MinorDecomp/Surface/Lemma101Contracts.lean`) for **Lemma 10.7** (`lem:band-step`:
"For `p ≥ 5` compute an integer `D`"), used by both `Lemma107Contract`
(`MinorDecomp/Surface/Lemma101Contracts.lean`) and `Lemma107PlanarContract`
(`MinorDecomp/Nest/Lemma108Contract.lean`).

Given any total computable function `D : ℕ → ℕ`, the procedure compiles a `Nat.Partrec.Code` `c`
computing `D` into bytecode `codeArr c`, loads it into scratch memory via `writeConstListProc`,
and evaluates `D p` exactly via the doubling-cap universal evaluator `evalCodeDoubling`
(`MinorDecomp/Folio/FolioApexCodeEval.lean`). Both space and time are bounded by a single computable
function `T_D : ℕ → ℕ` built from `minCodeCap c hc`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.FolioApexCodeEval

/-! ## Pure bounds and computability -/

private lemma le_minCodeCap_input (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    x ≤ minCodeCap c hc x := by
  have hrun := (runMachine_eq_some_iff c hc (minCodeCap c hc x) x).mpr le_rfl
  unfold runMachine at hrun
  split_ifs at hrun with h1
  exact h1.2

private lemma evalStepCost_le_linear (cap : ℕ) :
    evalStepCost cap ≤ 110 * (cap + 1) + 395 := by
  unfold evalStepCost
  have hsz : Nat.size cap ≤ cap := Nat.size_le.mpr Nat.lt_two_pow_self
  wr_omega

/-- Explicit computable time-and-space upper bound `T_D p` for `bandConstProc` on code `c`. -/
private noncomputable def bandConstBound (c : Nat.Partrec.Code) {D : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (D x)) (p : ℕ) : ℕ :=
  let m := minCodeCap c hc p
  (1 + (codeArr c).length + (4 + 10 * (m + 1))) +
    (7 * (codeArr c).length + 10 +
      4 * (2 * (m + 1)) * (110 * (2 * (m + 1) + 1) + 515) + 500) +
    (3 * codeSize c + 20)

private lemma computable_bandConstBound (c : Nat.Partrec.Code) {D : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (D x)) :
    Computable (bandConstBound c hc) := by
  have hm : Computable (minCodeCap c hc) := computable_minCodeCap c hc
  have hm1 : Computable (fun p => minCodeCap c hc p + 1) :=
    Primrec.nat_add.to_comp.comp hm (Computable.const 1)
  have h2m1 : Computable (fun p => 2 * (minCodeCap c hc p + 1)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) hm1
  have hsp : Computable (fun p => 1 + (codeArr c).length + (4 + 10 * (minCodeCap c hc p + 1))) :=
    Primrec.nat_add.to_comp.comp
      (Computable.const (1 + (codeArr c).length))
      (Primrec.nat_add.to_comp.comp (Computable.const 4)
        (Primrec.nat_mul.to_comp.comp (Computable.const 10) hm1))
  have hstep : Computable (fun p => 110 * (2 * (minCodeCap c hc p + 1) + 1) + 515) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 110)
        (Primrec.nat_add.to_comp.comp h2m1 (Computable.const 1)))
      (Computable.const 515)
  have hdoub : Computable (fun p =>
      4 * (2 * (minCodeCap c hc p + 1)) * (110 * (2 * (minCodeCap c hc p + 1) + 1) + 515)) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) h2m1)
      hstep
  have htm : Computable (fun p =>
      7 * (codeArr c).length + 10 +
        4 * (2 * (minCodeCap c hc p + 1)) * (110 * (2 * (minCodeCap c hc p + 1) + 1) + 515) + 500) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const (7 * (codeArr c).length + 10)) hdoub)
      (Computable.const 500)
  have hall : Computable (fun p =>
      (1 + (codeArr c).length + (4 + 10 * (minCodeCap c hc p + 1))) +
        (7 * (codeArr c).length + 10 +
          4 * (2 * (minCodeCap c hc p + 1)) * (110 * (2 * (minCodeCap c hc p + 1) + 1) + 515) + 500) +
        (3 * codeSize c + 20)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hsp htm)
      (Computable.const (3 * codeSize c + 20))
  exact hall.of_eq fun _ => rfl

private lemma bandConstBound_props (c : Nat.Partrec.Code) {D : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (D x)) (p : ℕ) :
    let m := minCodeCap c hc p
    let L := codeArr c
    20 ≤ bandConstBound c hc p ∧
    p < bandConstBound c hc p ∧
    L.length < bandConstBound c hc p ∧
    (∀ v ∈ L, v < bandConstBound c hc p) ∧
    1 + L.length + evalCodeDoublingSpace m ≤ bandConstBound c hc p ∧
    7 * L.length + 10 + evalCodeDoublingCost m + 100 ≤ bandConstBound c hc p := by
  wr_set m := minCodeCap c hc p
  wr_set L := codeArr c
  have hlen : L.length = 3 * codeSize c := codeArr_length c
  have hent := codeArr_entries_lt c
  have hp_le : p ≤ m := le_minCodeCap_input c hc p
  have hm1 : 1 ≤ m := minCodeCap_pos c hc p
  have hmax : max 1 m = m := Nat.max_eq_right hm1
  have hsp : evalCodeDoublingSpace m ≤ 4 + 10 * (m + 1) := by
    unfold evalCodeDoublingSpace; wr_omega
  have hcost : evalCodeDoublingCost m ≤
      4 * (2 * (m + 1)) * (110 * (2 * (m + 1) + 1) + 515) + 400 := by
    unfold evalCodeDoublingCost
    rw [hmax]
    have hs := evalStepCost_le_linear (2 * m)
    have h1 : evalStepCost (2 * m) + 120 ≤ 110 * (2 * (m + 1) + 1) + 515 := by wr_omega
    have h2 : 4 * (2 * m) ≤ 4 * (2 * (m + 1)) := by wr_omega
    have h3 : 4 * (2 * m) * (evalStepCost (2 * m) + 120) ≤
        4 * (2 * (m + 1)) * (110 * (2 * (m + 1) + 1) + 515) :=
      Nat.mul_le_mul h2 h1
    wr_omega
  unfold bandConstBound
  dsimp only [m, L] at *
  refine ⟨by wr_omega, by wr_omega, by wr_omega, fun v hv => ?_, by wr_omega, by wr_omega⟩
  have h1 := hent v hv
  wr_omega

/-! ## Word-RAM procedure, verification, and linkable module -/

/-- Exact evaluator for `bandConstSpec`: loads `codeArr c`, evaluates `D p` with
`evalCodeDoubling`, copies the result to `mem[hp]`, and returns the bump-allocator end pointer. -/
wram_def bandConstProc (loadCodeP evalDoubP : ℕ) (p, hp) {
  progPtr := hp + 1
  codeLen := loadCodeP(progPtr)
  work := progPtr + codeLen
  endPtr := evalDoubP(progPtr, p, work)
  val := mem[work]
  mem[hp] := val
  return endPtr
}

private lemma bandConstProc_meets {w : ℕ} {prog : Program} {f loadCodeP evalDoubP : ℕ}
    (c : Nat.Partrec.Code) {D : ℕ → ℕ} (hc : ∀ x, c.eval x = Part.some (D x))
    (hp : prog.procs[f]? = some (bandConstProc loadCodeP evalDoubP))
    (hLoad : Meets w prog loadCodeP (writeConstListSpec w (codeArr c)))
    (hDoub : Meets w prog evalDoubP (evalCodeDoublingSpec w c hc)) :
    Meets w prog f (bandConstSpec w D (bandConstBound c hc)) := by
  sep_enter ⟨p, rem⟩ with _hp5 _hDlt hfit
  wr_set L := codeArr c
  wr_set m := minCodeCap c hc p
  wr_set sp := evalCodeDoublingSpace m
  wr_set td := bandConstBound c hc p
  obtain ⟨htd20, hp_lt_td, hL_lt_td, hL_ent, hsp_le, htm_le⟩ := bandConstBound_props c hc p
  have hLlen : L.length = (codeArr c).length := rfl
  have hsp_eq : sp = evalCodeDoublingSpace (minCodeCap c hc p) := rfl
  have hw8 : 8 < 2 ^ w := by wr_omega
  have hp_lt_w : p < 2 ^ w := by wr_omega
  have hL_lt_w : L.length < 2 ^ w := by wr_omega
  have hL_w : ∀ v ∈ L, v < 2 ^ w := fun v hv => lt_of_lt_of_le (hL_ent v hv) (by wr_omega)
  have hsplit : td + rem = 1 + (L.length + ((sp + rem) + (td - (1 + L.length + sp)))) := by wr_omega
  rw [hsplit]
  sep_apply Assn.free_add' hp_1 1 (L.length + ((sp + rem) + (td - (1 + L.length + sp))))
  sep_apply Assn.free_add' (hp_1 + 1) L.length ((sp + rem) + (td - (1 + L.length + sp)))
  sep_apply Assn.free_add' (hp_1 + 1 + L.length) (sp + rem) (td - (1 + L.length + sp))
  sep_step -- progPtr := hp + 1
  sep_step from (hp_1 + 1) -- codeLen := loadCodeP(progPtr)
  sep_step -- work := progPtr + codeLen
  subst hwork
  sep_step from (p, rem) -- endPtr := evalDoubP(progPtr, p, work)
  sep_step -- val := mem[work]
  sep_step -- mem[hp] := val
  sep_run -- return endPtr
  have hfold :
      Assn.list (hp_1 + 1) L * (hp_1 + 1 + L.length ↦ D p) *
        Assn.block (hp_1 + 1 + L.length + 1) (endPtr - (hp_1 + 1 + L.length + 1)) ≤
      Assn.block (hp_1 + 1) (endPtr - (hp_1 + 1)) := by
    have h1 : (hp_1 + 1 + L.length ↦ D p) ≤ Assn.block (hp_1 + 1 + L.length) 1 := by
      rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
    calc _ ≤ Assn.block (hp_1 + 1) L.length * Assn.block (hp_1 + 1 + L.length) 1 *
            Assn.block (hp_1 + 1 + L.length + 1) (endPtr - (hp_1 + 1 + L.length + 1)) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) h1) le_rfl
      _ = Assn.block (hp_1 + 1) (L.length + 1) *
            Assn.block (hp_1 + 1 + (L.length + 1)) (endPtr - (hp_1 + 1 + (L.length + 1))) := by
          rw [← Assn.block_add, show hp_1 + 1 + L.length + 1 = hp_1 + 1 + (L.length + 1) by wr_omega]
      _ = Assn.block (hp_1 + 1) (endPtr - (hp_1 + 1)) := by
          rw [← Assn.block_add]; congr 1; wr_omega
  rw [show ((List.replicate 1 0).set 0 (D p)) = [D p] by rfl, Assn.list_singleton]
  sep_apply hfold
  sep_entail

private def bandConstMod (c : Nat.Partrec.Code) : Module String :=
  ⟨folioApexCodeEvalMod.procs ++
    [("bcLoadCode", fun _ => writeConstListProc (codeArr c)),
     ("bcEval", fun idx => bandConstProc (idx "bcLoadCode") (idx "folioApexEvalCodeDoubling"))]⟩

private lemma bandConstMod_noRand (c : Nat.Partrec.Code) : (bandConstMod c).NoRand := by
  intro q hq idx
  simp only [bandConstMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | rfl | rfl
  · exact folioApexCodeEvalMod_noRand q h idx
  · exact writeConstListProc_noRand (codeArr c)
  · unfold bandConstProc; wram_no_rand

private lemma bandConstMod_names_nodup (c : Nat.Partrec.Code) : (bandConstMod c).names.Nodup := by
  have heq : (bandConstMod c).names = folioApexCodeEvalMod.names ++ ["bcLoadCode", "bcEval"] := by
    simp [bandConstMod, Module.names]
  rw [heq]; unfold folioApexCodeEvalMod Module.names; decide

/-- **Exact constant evaluator for Lemma 10.7 (`bandConstSpec`).**

For every total computable function `D : ℕ → ℕ`, there exist a computable time-and-space bound
`T_D : ℕ → ℕ` and one deterministic linkable `Module String` with entry `entry` meeting
`bandConstSpec w D T_D` at every word size `w`. Discharges `constEntry` for both
`Lemma107Contract` (`MinorDecomp/Surface/Lemma101Contracts.lean`) and `Lemma107PlanarContract`
(`MinorDecomp/Nest/Lemma108Contract.lean`). -/
public theorem exists_bandConst_of_computable {D : ℕ → ℕ} (hD : Computable D) :
    ∃ (T_D : ℕ → ℕ), Computable T_D ∧ ∃ (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (bandConstSpec w D T_D) := by
  obtain ⟨c, hc0⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hD.partrec)
  have hc : ∀ x, c.eval x = Part.some (D x) := fun x => congrFun hc0 x
  refine ⟨bandConstBound c hc, computable_bandConstBound c hc, bandConstMod c, "bcEval",
    bandConstMod_noRand c, bandConstMod_names_nodup c,
    by simp [bandConstMod, Module.names], fun w prog idx hPl => ?_⟩
  have hEvalMod := folioApexCodeEvalMod_meets (w := w)
    (fun n b hb => hPl n b (by simp [bandConstMod, hb]))
  have hLoad := writeConstListProc_meets (w := w) (codeArr c)
    (hPl "bcLoadCode" (fun _ => writeConstListProc (codeArr c)) (by simp [bandConstMod]))
  exact bandConstProc_meets c hc
    (hPl "bcEval" (fun i => bandConstProc (i "bcLoadCode") (i "folioApexEvalCodeDoubling"))
      (by simp [bandConstMod]))
    hLoad (hEvalMod.2.2.2.1 c D hc).1

end MinorDecomp
