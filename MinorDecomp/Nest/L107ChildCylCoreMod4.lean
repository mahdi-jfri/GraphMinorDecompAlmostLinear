module

public import MinorDecomp.Nest.L107ChildCylCoreMod1
public import MinorDecomp.Nest.L107ChildCylCoreMod2
public import MinorDecomp.Nest.L107ChildRefineAlgo
import MinorDecomp.Nest.L107ChildCylStage4
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4 Sub-Module of `l107ChildCylCore` (`L107ChildCylCoreMod4`)

Packages Stage 4 (`"l107ChildCylStage4"`) together with its Stage 4-specific callees down to
leaf procedures (`l107ChildCylBuildMaps`, `l107ExtractTraceLabels`, `l107CopyLabMap`,
`l107PrepRefine`, `l107ChildRefineBdry`, `l107FindOneCorner`, `pcAddEdge`) into a deterministic
`WordRAM.Module String`.

Reuses `"l107c:copySlice"` from `l107ChildCylCoreMod1` and `"l107c:copy"` from
`l107ChildCylCoreMod2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

@[expose] public section

/-- Stage 4 sub-module of `l107ChildCylCore`: Stage 4 and its non-shared callees (8 procedures). -/
def l107ChildCylCoreMod4 : Module String :=
  ⟨[("l107c:extractTraceLabels", fun _ => l107ExtractTraceLabels),
    ("l107c:copyLabMap", fun _ => l107CopyLabMap),
    ("l107c:prepRefine", fun _ => l107PrepRefine),
    ("l107c:findOneCorner", fun _ => l107FindOneCorner),
    ("l107c:addEdge", fun _ => pcAddEdge),
    ("l107c:refineBdry", fun i => l107ChildRefineBdry
      (i "l107c:findOneCorner") (i "l107c:addEdge")),
    ("l107c:buildMaps", fun i => l107ChildCylBuildMaps
      (i "l107c:copy") (i "l107c:copySlice") (i "l107c:extractTraceLabels")
      (i "l107c:copyLabMap") (i "l107c:prepRefine") (i "l107c:refineBdry")),
    ("l107ChildCylStage4", fun i => l107ChildCylStage4 (i "l107c:buildMaps"))]⟩

/-- Procedure names in `l107ChildCylCoreMod4`. -/
def l107ChildCylCoreMod4Names : List String :=
  ["l107c:extractTraceLabels", "l107c:copyLabMap", "l107c:prepRefine", "l107c:findOneCorner",
   "l107c:addEdge", "l107c:refineBdry", "l107c:buildMaps", "l107ChildCylStage4"]

end

public section

theorem l107ChildCylCoreMod4_names_nodup : l107ChildCylCoreMod4.names.Nodup :=
  nodup_of_check (by decide)

theorem l107ChildCylCoreMod4_noRand : l107ChildCylCoreMod4.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- In every placement of `l107ChildCylCoreMod1`, `l107ChildCylCoreMod2`, and
`l107ChildCylCoreMod4`, `"l107ChildCylStage4"` meets `l107ChildCylStage4Spec w` with cost
`l107ChildCylStage4Cost`. -/
theorem l107ChildCylCoreMod4_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h1 : l107ChildCylCoreMod1.Placed p idx)
    (h2 : l107ChildCylCoreMod2.Placed p idx)
    (h4 : l107ChildCylCoreMod4.Placed p idx) :
    Meets w p (idx "l107ChildCylStage4") ((l107ChildCylStage4Spec w).withCost fun s _ =>
      l107ChildCylStage4Cost (s.d.sph s.o).words.length) := by
  have hCopy := l107ChildCylCoreMod2_copy_meets (w := w) h2
  have hSlice := l107ChildCylCoreMod1_copySlice_meets (w := w) h1
  have hExt := l107ExtractTraceLabels_meets (w := w)
    (h4.get (n := "l107c:extractTraceLabels") (by simp [l107ChildCylCoreMod4]; rfl))
  have hLab := l107CopyLabMap_meets (w := w)
    (h4.get (n := "l107c:copyLabMap") (by simp [l107ChildCylCoreMod4]; rfl))
  have hPrep := l107PrepRefine_meets (w := w)
    (h4.get (n := "l107c:prepRefine") (by simp [l107ChildCylCoreMod4]; rfl))
  have hFind := l107FindOneCorner_meets (w := w)
    (h4.get (n := "l107c:findOneCorner") (by simp [l107ChildCylCoreMod4]; rfl))
  have hAdd := pcAddEdge_meets (w := w)
    (h4.get (n := "l107c:addEdge") (by simp [l107ChildCylCoreMod4]; rfl))
  have hRef := l107ChildRefineBdry_meets
    (h4.get (n := "l107c:refineBdry") (by simp [l107ChildCylCoreMod4]; rfl)) hFind hAdd
  have hBuild := l107ChildCylBuildMaps_meets
    (h4.get (n := "l107c:buildMaps") (by simp [l107ChildCylCoreMod4]; rfl))
    hCopy hSlice hExt hLab hPrep hRef
  exact l107ChildCylStage4_meets
    (h4.get (n := "l107ChildCylStage4") (by simp [l107ChildCylCoreMod4]; rfl)) hBuild

end

end MinorDecomp
