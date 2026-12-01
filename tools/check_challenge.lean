import Lean

/-!
# The challenge has the library's definitions

    lake build Comparator
    lake env lean --run tools/check_challenge.lean [MODULE]

`Comparator/Challenge.lean` states Theorems 2.1 and 2.2 over its own copies of the definitions
they use, and `Comparator/Solution.lean` proves them over the library's definitions. Comparator
matches the two files by the constants that the two theorem statements depend on, by name and
content. This program checks the same thing.

It loads the environment of `Comparator.Challenge` and, separately, that of MODULE (by default
`Comparator.Solution`). It collects the constants that the types of the two theorems use, then
the constants used by their types and values, and so on, together with the constructors and
recursors of each inductive type. For each collected constant that `Comparator.Challenge` makes,
it checks that the other environment has a constant with the same name, kind, universe
parameters, type and value, compared as expressions, and with the same other fields. For the two
theorems it checks only the kind, universe parameters and type, since the challenge proves them
with `sorry`. It prints the number of constants compared, then `CHALLENGE MATCHES` or each
mismatch, and in the second case it exits with code 1.
-/

open Lean

/-- The kind of a constant. -/
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The theorems that the challenge states with `sorry`. -/
def theorems : List Name := [`MinorDecomp.theorem_2_1, `MinorDecomp.theorem_2_2]

/-- How the constant `c` of the challenge differs from the constant `s` of the solution, or
`none` if they agree. -/
def difference (c s : ConstantInfo) : Option String :=
  if kind c != kind s then some s!"kind ({kind c} in the challenge, {kind s} in the solution)"
  else if c.levelParams != s.levelParams then some "universe parameters"
  else if c.type != s.type then some "type"
  else if theorems.contains c.name then none
  else if c.value? (allowOpaque := true) != s.value? (allowOpaque := true) then some "value"
  else if c != s then some "other fields"
  else none

/-- The environment of the module `m` with everything it imports. -/
def load (m : Name) : IO Environment :=
  importModules #[{ module := m }] {} (loadExts := false)

/-- The constants that `c` refers to directly: those in its type and value, and the
constructors and recursors of an inductive type. -/
def uses (c : ConstantInfo) : Array Name := Id.run do
  let mut out := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then
    out := out ++ v.getUsedConstants
  if let .inductInfo i := c then
    out := out ++ i.ctors.toArray ++ #[mkRecName i.name]
  if let .ctorInfo i := c then
    out := out.push i.induct
  return out

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let other := (args.head?.map String.toName).getD `Comparator.Solution
  let challenge ← load `Comparator.Challenge
  let solution ← load other
  let some idx := challenge.getModuleIdx? `Comparator.Challenge
    | throw (IO.userError "Comparator.Challenge is not loaded")
  let mine := challenge.header.moduleData[idx.toNat]!.constNames
  let mut bad : Array String := #[]
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for t in theorems do
    match challenge.find? t with
    | none => bad := bad.push s!"{t}: not in the challenge"
    | some c => seen := seen.insert t; todo := todo ++ c.type.getUsedConstants
  let mut compared := 0
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := challenge.find? n | bad := bad.push s!"{n}: not found in the challenge"; continue
    if !mine.contains n then continue
    todo := todo ++ uses c
    compared := compared + 1
    match solution.find? n with
    | none => bad := bad.push s!"{n}: not in {other}"
    | some s =>
      if let some why := difference c s then
        bad := bad.push s!"{n}: different {why}"
  for t in theorems do
    if let (some c, some s) := (challenge.find? t, solution.find? t) then
      compared := compared + 1
      if let some why := difference c s then
        bad := bad.push s!"{t}: different {why}"
  IO.println s!"compared {compared} constants of Comparator.Challenge"
  if bad.isEmpty then
    IO.println "CHALLENGE MATCHES"
    return 0
  for b in bad do
    IO.println b
  IO.println s!"{bad.size} mismatches"
  return 1
