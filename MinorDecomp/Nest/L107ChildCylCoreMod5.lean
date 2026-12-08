module

public import MinorDecomp.Nest.L107ChildCylCoreMod1
public import MinorDecomp.Nest.L107ChildCylCoreMod2
public import MinorDecomp.Nest.L107ChildCylEmitHead
import MinorDecomp.Nest.L107ChildCylStage5
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 5 Sub-Module of `l107ChildCylCore` (`L107ChildCylCoreMod5`)

Packages Stage 5 (`"l107ChildCylStage5"`) together with its Stage 5-specific callees down to
leaf procedures (`l107EmitCylP0To3`, `l107EmitSites`, `l107CopyRevMap`, `l107EmitGraph`,
`l107EmitNodeMap`, `l107EmitSurvCells`, `l107EmitOneCell`) into a deterministic
`WordRAM.Module String`.

Reuses `"l107c:liftCycle"` from `l107ChildCylCoreMod1` and `"l107c:copy"` from
`l107ChildCylCoreMod2`. Exports placement theorems for `"l107c:emitNodeMap"` (shared with Stage 6)
and `"l107c:emitCylP0To3"`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Stage 5 sub-module of `l107ChildCylCore`: Stage 5 and its non-shared callees (8 procedures). -/
def l107ChildCylCoreMod5 : Module String :=
  ⟨[("l107c:copyRevMap", fun _ => l107CopyRevMap),
    ("l107c:emitSites", fun i => l107EmitSites (i "l107c:liftCycle") (i "l107c:copyRevMap")),
    ("l107c:emitGraph", fun _ => l107EmitGraph),
    ("l107c:emitNodeMap", fun i => l107EmitNodeMap (i "l107c:copy")),
    ("l107c:emitOneCell", fun i => l107EmitOneCell (i "l107c:liftCycle")),
    ("l107c:emitSurvCells", fun i => l107EmitSurvCells (i "l107c:emitOneCell")),
    ("l107c:emitCylP0To3", fun i => l107EmitCylP0To3
      (i "l107c:liftCycle") (i "l107c:emitSites") (i "l107c:emitGraph")
      (i "l107c:emitNodeMap") (i "l107c:emitSurvCells")),
    ("l107ChildCylStage5", fun i => l107ChildCylStage5 (i "l107c:emitCylP0To3"))]⟩

/-- Procedure names in `l107ChildCylCoreMod5`. -/
def l107ChildCylCoreMod5Names : List String :=
  ["l107c:copyRevMap", "l107c:emitSites", "l107c:emitGraph", "l107c:emitNodeMap",
   "l107c:emitOneCell", "l107c:emitSurvCells", "l107c:emitCylP0To3", "l107ChildCylStage5"]

end

public section

theorem l107ChildCylCoreMod5_names_nodup : l107ChildCylCoreMod5.names.Nodup := by
  fast_names_nodup

theorem l107ChildCylCoreMod5_noRand : l107ChildCylCoreMod5.NoRand :=
  Module.noRand_of_check fun _ => rfl

theorem l107ChildCylCoreMod5_emitNodeMap_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h2 : l107ChildCylCoreMod2.Placed p idx)
    (h5 : l107ChildCylCoreMod5.Placed p idx) :
    Meets w p (idx "l107c:emitNodeMap") ((l107EmitNodeMapSpec w).withCost fun s _ =>
      l107EmitNodeMapCost s.t0.length) :=
  l107EmitNodeMap_meets
    (h5.get (n := "l107c:emitNodeMap") (by simp [l107ChildCylCoreMod5]; rfl))
    (l107ChildCylCoreMod2_copy_meets h2)

/-- In every placement of `l107ChildCylCoreMod1`, `l107ChildCylCoreMod2`, and
`l107ChildCylCoreMod5`, `"l107c:emitCylP0To3"` meets `l107EmitCylP0To3Spec w` with cost
`l107EmitCylP0To3Cost`. -/
theorem l107ChildCylCoreMod5_emitP0To3_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h1 : l107ChildCylCoreMod1.Placed p idx)
    (h2 : l107ChildCylCoreMod2.Placed p idx)
    (h5 : l107ChildCylCoreMod5.Placed p idx) :
    Meets w p (idx "l107c:emitCylP0To3") ((l107EmitCylP0To3Spec w).withCost fun s _ =>
      l107EmitCylP0To3Cost s.eList.length s.top.length s.rcT0.length s.ctrPorts.length
        s.vCtr.length s.eCtr.length
        (l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv).length
        s.survKs.length) := by
  have hLift := l107ChildCylCoreMod1_liftCycle_meets (w := w) h1
  have hRev := l107CopyRevMap_meets (w := w)
    (h5.get (n := "l107c:copyRevMap") (by simp [l107ChildCylCoreMod5]; rfl))
  have hSites := l107EmitSites_meets
    (h5.get (n := "l107c:emitSites") (by simp [l107ChildCylCoreMod5]; rfl)) hLift hRev
  have hGraph := l107EmitGraph_meets (w := w)
    (h5.get (n := "l107c:emitGraph") (by simp [l107ChildCylCoreMod5]; rfl))
  have hMap := l107ChildCylCoreMod5_emitNodeMap_meets (w := w) h2 h5
  have hOneCell := l107EmitOneCell_meets
    (h5.get (n := "l107c:emitOneCell") (by simp [l107ChildCylCoreMod5]; rfl)) hLift
  have hSurv := l107EmitSurvCells_meets
    (h5.get (n := "l107c:emitSurvCells") (by simp [l107ChildCylCoreMod5]; rfl)) hOneCell
  exact l107EmitCylP0To3_meets
    (h5.get (n := "l107c:emitCylP0To3") (by simp [l107ChildCylCoreMod5]; rfl))
    hLift hSites hGraph hMap hSurv

/-- In every placement of `l107ChildCylCoreMod1`, `l107ChildCylCoreMod2`, and
`l107ChildCylCoreMod5`, `"l107ChildCylStage5"` meets `l107ChildCylStage5Spec w` with cost
`l107ChildCylStage5Cost`. -/
theorem l107ChildCylCoreMod5_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h1 : l107ChildCylCoreMod1.Placed p idx)
    (h2 : l107ChildCylCoreMod2.Placed p idx)
    (h5 : l107ChildCylCoreMod5.Placed p idx) :
    Meets w p (idx "l107ChildCylStage5") ((l107ChildCylStage5Spec w).withCost fun s _ =>
      l107ChildCylStage5Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)) :=
  l107ChildCylStage5_meets
    (h5.get (n := "l107ChildCylStage5") (by simp [l107ChildCylCoreMod5]; rfl))
    (l107ChildCylCoreMod5_emitP0To3_meets h1 h2 h5)

end

end MinorDecomp
