module

public import MinorDecomp.Nest.L107ChildCylCoreMod1
public import MinorDecomp.Nest.L107ChildCylCoreMod2
public import MinorDecomp.Nest.L107ChildCylCoreMod5
public import MinorDecomp.Nest.L107ChildCylEmitTail
import MinorDecomp.Nest.L107ChildCylStage6
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 6 Sub-Module of `l107ChildCylCore` (`L107ChildCylCoreMod6`)

Packages Stage 6 (`"l107ChildCylStage6"`) together with its Stage 6-specific callees down to
leaf procedures (`l107EmitCylP4To8`, `l107EmitShrunkFaces`, `l107EmitCylTail`,
`l107EmitMappedRange`, `l107EmitRaySlices`, `l107EmitFixedChunks`, `l107EmitChordParts`,
`l107EmitOneIntChord`, `l107EmitChordRow`) into a deterministic `WordRAM.Module String`.

Reuses `"l107c:liftCycle"` from `l107ChildCylCoreMod1`, `"l107c:copy"` from
`l107ChildCylCoreMod2`, and `"l107c:emitNodeMap"` from `l107ChildCylCoreMod5`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Stage 6 sub-module of `l107ChildCylCore`: Stage 6 and its non-shared callees (10 procedures). -/
def l107ChildCylCoreMod6 : Module String :=
  ⟨[("l107c:emitShrunkFaces", fun _ => l107EmitShrunkFaces),
    ("l107c:emitCylP4To8", fun i => l107EmitCylP4To8
      (i "l107c:emitNodeMap") (i "l107c:emitShrunkFaces")),
    ("l107c:emitMappedRange", fun i => l107EmitMappedRange (i "l107c:liftCycle")),
    ("l107c:emitRaySlices", fun i => l107EmitRaySlices (i "l107c:liftCycle")),
    ("l107c:emitFixedChunks", fun i => l107EmitFixedChunks (i "l107c:copy")),
    ("l107c:emitChordRow", fun _ => l107EmitChordRow),
    ("l107c:emitOneIntChord", fun i => l107EmitOneIntChord (i "l107c:emitChordRow")),
    ("l107c:emitChordParts", fun i => l107EmitChordParts (i "l107c:emitOneIntChord")),
    ("l107c:emitCylTail", fun i => l107EmitCylTail
      (i "l107c:emitMappedRange") (i "l107c:emitRaySlices")
      (i "l107c:emitFixedChunks") (i "l107c:emitChordParts")),
    ("l107ChildCylStage6", fun i => l107ChildCylStage6
      (i "l107c:emitCylP4To8") (i "l107c:emitCylTail"))]⟩

/-- Procedure names in `l107ChildCylCoreMod6`. -/
def l107ChildCylCoreMod6Names : List String :=
  ["l107c:emitShrunkFaces", "l107c:emitCylP4To8", "l107c:emitMappedRange", "l107c:emitRaySlices",
   "l107c:emitFixedChunks", "l107c:emitChordRow", "l107c:emitOneIntChord", "l107c:emitChordParts",
   "l107c:emitCylTail", "l107ChildCylStage6"]

end

public section

theorem l107ChildCylCoreMod6_names_nodup : l107ChildCylCoreMod6.names.Nodup := by
  fast_names_nodup

theorem l107ChildCylCoreMod6_noRand : l107ChildCylCoreMod6.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- In every placement of `l107ChildCylCoreMod1`, `l107ChildCylCoreMod2`,
`l107ChildCylCoreMod5`, and `l107ChildCylCoreMod6`, `"l107ChildCylStage6"` meets
`l107ChildCylStage6Spec w` with cost `l107ChildCylStage6Cost`. -/
theorem l107ChildCylCoreMod6_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h1 : l107ChildCylCoreMod1.Placed p idx)
    (h2 : l107ChildCylCoreMod2.Placed p idx)
    (h5 : l107ChildCylCoreMod5.Placed p idx)
    (h6 : l107ChildCylCoreMod6.Placed p idx) :
    Meets w p (idx "l107ChildCylStage6") ((l107ChildCylStage6Spec w).withCost fun s _ =>
      l107ChildCylStage6Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)) := by
  have hLift := l107ChildCylCoreMod1_liftCycle_meets (w := w) h1
  have hCopy := l107ChildCylCoreMod2_copy_meets (w := w) h2
  have hMap := l107ChildCylCoreMod5_emitNodeMap_meets (w := w) h2 h5
  have hShrunk := l107EmitShrunkFaces_meets (w := w)
    (h6.get (n := "l107c:emitShrunkFaces") (by simp [l107ChildCylCoreMod6]; rfl))
  have hP48 := l107EmitCylP4To8_meets
    (h6.get (n := "l107c:emitCylP4To8") (by simp [l107ChildCylCoreMod6]; rfl)) hMap hShrunk
  have hMR := l107EmitMappedRange_meets
    (h6.get (n := "l107c:emitMappedRange") (by simp [l107ChildCylCoreMod6]; rfl)) hLift
  have hRS := l107EmitRaySlices_meets
    (h6.get (n := "l107c:emitRaySlices") (by simp [l107ChildCylCoreMod6]; rfl)) hLift
  have hFC := l107EmitFixedChunks_meets
    (h6.get (n := "l107c:emitFixedChunks") (by simp [l107ChildCylCoreMod6]; rfl)) hCopy
  have hRow := l107EmitChordRow_meets (w := w)
    (h6.get (n := "l107c:emitChordRow") (by simp [l107ChildCylCoreMod6]; rfl))
  have hOneInt := l107EmitOneIntChord_meets
    (h6.get (n := "l107c:emitOneIntChord") (by simp [l107ChildCylCoreMod6]; rfl)) hRow
  have hChords := l107EmitChordParts_meets
    (h6.get (n := "l107c:emitChordParts") (by simp [l107ChildCylCoreMod6]; rfl)) hOneInt
  have hTail := l107EmitCylTail_meets
    (h6.get (n := "l107c:emitCylTail") (by simp [l107ChildCylCoreMod6]; rfl))
    hMR hRS hFC hChords
  exact l107ChildCylStage6_meets
    (h6.get (n := "l107ChildCylStage6") (by simp [l107ChildCylCoreMod6]; rfl)) hP48 hTail

end

end MinorDecomp
