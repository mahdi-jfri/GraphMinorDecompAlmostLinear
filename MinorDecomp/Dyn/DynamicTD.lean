module

public import MinorDecomp.Dyn.HeightImprove

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MinorDecomp.Wram.FastArithHook

/-!
# The path prefix of an edge insertion (`[Dyn2023, §7.1]`)

When the dynamic tree decomposition of `[Dyn2023, §7]` inserts an edge `uv` and no bag holds both
ends, it adds `u` to every bag on the paths from the top nodes of `u` and `v` to the root. This file
defines the path to the root of a node (`pathToRoot`) and the decomposition with `u` added on a set
of nodes (`addVertexOnPrefix`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

section InitEmpty

end InitEmpty

/-! ## Adding a vertex on a path prefix -/

section SingleUpdate

/-- Root-to-node path `{a | T.Ancestor a t}` in any `RootedTree V`. -/
noncomputable def pathToRoot {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) (t : V) :
    Finset V :=
  letI := Classical.decPred (fun a => T.Ancestor a t)
  Finset.univ.filter fun a => T.Ancestor a t

/-- The bag-insertion decomposition `D₁` formed by adding vertex `u` to every bag on
`W := pathToRoot D.tree (top u) ∪ pathToRoot D.tree (top v)` (`[Dyn2023, §7.1]`). -/
noncomputable def addVertexOnPrefix {m : ℕ} (D : RootedTD (Fin m)) (W : Finset (Fin m))
    (u : ℕ) : RootedTD (Fin m) where
  tree := D.tree
  bag := fun t => if t ∈ W then insert u (D.bag t) else D.bag t

namespace AddEdgeRun

end AddEdgeRun

end SingleUpdate

section Lemma3_9

namespace DynTDRun

end DynTDRun

end Lemma3_9

end MinorDecomp.Dyn
