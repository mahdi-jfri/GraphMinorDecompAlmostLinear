module

public import MinorDecomp.Wram.FastArithOption
public meta import MinorDecomp.Wram.FastArithOption
public import MinorDecomp.Wram.FastArithChain
public meta import MinorDecomp.Wram.FastArithChain
public import MinorDecomp.Wram.FastTactics
public meta import MinorDecomp.Wram.FastTactics

/-!
# Fast Arithmetic & Algebraic Proof-Term Hook (`FastArithHook`)

Registers direct core proof-term front-ends on five finishing tactics:
* `WordRAM.wr_omega` and `Lean.Parser.Tactic.omega` (`FastArithChain.prove`),
* `Lean.Parser.Tactic.acRfl` (`FastTactics.FastACRfl.prove`),
* `Mathlib.Tactic.Ring.ring1` — also covering `ring` (`FastTactics.FastRing.prove`),
* `WordRAM.FastLinarith.wr_linarith` and `Mathlib.Tactic.linarith` (`FastTactics.FastLinarith.prove`).

The hook imports only `FastArithChain` and `FastTactics` (core `Lean`, no `WordRAM` or `Mathlib`
imports) so adding `import MinorDecomp.Wram.FastArithHook` to any module cannot introduce extra
`simp` or `congr` lemmas into its environment. When a fast prover succeeds, it closes the main goal
with a small direct proof term wrapped in a fresh opaque `._proof_` lemma. Otherwise it restores
state completely and fails immediately via `throwUnsupportedSyntax` so the existing elaborator runs
unchanged.
-/

public meta section

namespace MinorDecomp.Wram.FastArithHook

open Lean Elab Tactic Meta

/-- True if an `omega` / `wr_omega` invocation carries explicit `optConfig` flags. -/
def hasOptConfig (stx : Syntax) : Bool :=
  if stx.getNumArgs > 1 then
    let cfg := stx[1]
    cfg.getNumArgs > 0 && cfg[0].getNumArgs > 0
  else false

def evalFastWrOmega : Tactic := fun stx => do
  unless fastArith.get (← getOptions) do throwUnsupportedSyntax
  if hasOptConfig stx then throwUnsupportedSyntax
  let g ← getMainGoal
  if ← MinorDecomp.Wram.FastArithChain.prove g (useCache := true) then
    replaceMainGoal []
  else
    throwUnsupportedSyntax

run_cmd do
  Lean.Elab.Tactic.tacticElabAttribute.ext.add
    { key := `WordRAM.wr_omega
      declName := ``evalFastWrOmega
      isBuiltin := false
      value := evalFastWrOmega }
    .global

@[tactic Lean.Parser.Tactic.omega] def evalFastOmega : Tactic := fun stx => do
  unless fastArith.get (← getOptions) do throwUnsupportedSyntax
  if hasOptConfig stx then throwUnsupportedSyntax
  let g ← getMainGoal
  if ← MinorDecomp.Wram.FastArithChain.prove g then
    replaceMainGoal []
  else
    throwUnsupportedSyntax

@[tactic Lean.Parser.Tactic.acRfl] def evalFastACRfl : Tactic := fun _stx => do
  unless fastArith.get (← getOptions) do throwUnsupportedSyntax
  let g ← getMainGoal
  if ← MinorDecomp.Wram.FastTactics.FastACRfl.prove g then
    replaceMainGoal []
  else
    throwUnsupportedSyntax

def evalFastRing1 : Tactic := fun stx => do
  unless fastArith.get (← getOptions) do throwUnsupportedSyntax
  -- `ring1` syntax: `"ring1" "!"?` — skip `ring1!`
  if stx.getNumArgs > 1 && stx[1].getNumArgs > 0 then throwUnsupportedSyntax
  let g ← getMainGoal
  if ← MinorDecomp.Wram.FastTactics.FastRing.prove g then
    replaceMainGoal []
  else
    throwUnsupportedSyntax

/-- Shared fast front-end for `wr_linarith` and `linarith` (`"..." "!"? linarithArgsRest`). -/
def evalFastLinarith : Tactic := fun stx => do
  unless fastArith.get (← getOptions) do throwUnsupportedSyntax
  -- Skip `!` (reducible transparency override)
  if stx.getNumArgs > 1 && stx[1].getNumArgs > 0 then throwUnsupportedSyntax
  if stx.getNumArgs < 3 then throwUnsupportedSyntax
  let rest := stx[2]
  -- `linarithArgsRest := optConfig (&" only")? (" [" term,* "]")?`
  if rest.getNumArgs < 3 then throwUnsupportedSyntax
  let cfg := rest[0]
  if cfg.getNumArgs > 0 && cfg[0].getNumArgs > 0 then throwUnsupportedSyntax
  let isOnly := rest[1].getNumArgs > 0
  let argsNode := rest[2]
  let extraTerms : Array Term :=
    if argsNode.getNumArgs >= 2 then
      argsNode[1].getSepArgs.map (⟨·⟩)
    else #[]
  let g ← getMainGoal
  if ← MinorDecomp.Wram.FastTactics.FastLinarith.prove g isOnly extraTerms then
    replaceMainGoal []
  else
    throwUnsupportedSyntax

run_cmd do
  Lean.Elab.Tactic.tacticElabAttribute.ext.add
    { key := `Mathlib.Tactic.Ring.ring1
      declName := ``evalFastRing1
      isBuiltin := false
      value := evalFastRing1 }
    .global
  Lean.Elab.Tactic.tacticElabAttribute.ext.add
    { key := `WordRAM.FastLinarith.wr_linarith
      declName := ``evalFastLinarith
      isBuiltin := false
      value := evalFastLinarith }
    .global
  Lean.Elab.Tactic.tacticElabAttribute.ext.add
    { key := `Mathlib.Tactic.linarith
      declName := ``evalFastLinarith
      isBuiltin := false
      value := evalFastLinarith }
    .global

end MinorDecomp.Wram.FastArithHook
