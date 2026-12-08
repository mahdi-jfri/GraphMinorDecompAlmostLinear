module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
public import MinorDecomp.Nest.L107ChildPrepAlgo
public import WordRAM.Std.Array
import MinorDecomp.Nest.L107ChildCylStage2
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2 Sub-Module of `l107ChildCylCore` (`L107ChildCylCoreMod2`)

Packages Stage 2 (`"l107ChildCylStage2"`) together with all of its callees down to leaf
procedures (`l107ChildBuildOpeningSets`, `WordRAM.Std.copy`, `l107BuildRimMasks`,
`l107ScanSurvCells`, `l107BuildHoleV`, `l107BuildCtrV`, `l107BuildHoleE`, `l107BuildCtrE`, etc.)
into a self-contained deterministic `WordRAM.Module String`.

Exports placement theorems for `"l107c:copy"` (shared with Stages 4, 5, and 6) and
`"l107c:buildOpeningSets"` (`l107ChildBuildOpeningSetsSpec w`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Stage 2 sub-module of `l107ChildCylCore`: Stage 2 and all its callees (17 procedures). -/
def l107ChildCylCoreMod2 : Module String :=
  ⟨[("l107c:copy", fun _ => copy),
    ("l107c:markSlice", fun _ => l107MarkSlice),
    ("l107c:markGammaLabs", fun _ => l107MarkGammaLabs),
    ("l107c:buildRimMasksPos", fun i => l107BuildRimMasksPos
      (i "l107c:markSlice") (i "l107c:markGammaLabs")),
    ("l107c:buildRimMasks", fun i => l107BuildRimMasks
      (i "l107c:markSlice") (i "l107c:buildRimMasksPos")),
    ("l107c:markCellVE", fun i => l107MarkCellVE (i "l107c:markSlice")),
    ("l107c:scanOneSurv", fun i => l107ScanOneSurv (i "l107c:markCellVE")),
    ("l107c:scanSurvCells", fun i => l107ScanSurvCells (i "l107c:scanOneSurv")),
    ("l107c:checkHole", fun _ => l107CheckHole),
    ("l107c:fixupInv", fun _ => l107FixupInv),
    ("l107c:buildHoleV", fun i => l107BuildHoleV (i "l107c:checkHole") (i "l107c:fixupInv")),
    ("l107c:checkCtr", fun _ => l107CheckCtr),
    ("l107c:buildCtrV", fun i => l107BuildCtrV (i "l107c:checkCtr")),
    ("l107c:buildHoleE", fun i => l107BuildHoleE (i "l107c:checkHole") (i "l107c:fixupInv")),
    ("l107c:buildCtrE", fun i => l107BuildCtrE (i "l107c:checkCtr")),
    ("l107c:buildOpeningSets", fun i => l107ChildBuildOpeningSets
      (i "l107c:buildRimMasks") (i "l107c:scanSurvCells") (i "l107c:buildHoleV")
      (i "l107c:buildCtrV") (i "l107c:buildHoleE") (i "l107c:buildCtrE")),
    ("l107ChildCylStage2", fun i => l107ChildCylStage2
      (i "l107c:buildOpeningSets") (i "l107c:copy"))]⟩

/-- Procedure names in `l107ChildCylCoreMod2`. -/
def l107ChildCylCoreMod2Names : List String :=
  ["l107c:copy", "l107c:markSlice", "l107c:markGammaLabs", "l107c:buildRimMasksPos",
   "l107c:buildRimMasks", "l107c:markCellVE", "l107c:scanOneSurv", "l107c:scanSurvCells",
   "l107c:checkHole", "l107c:fixupInv", "l107c:buildHoleV", "l107c:checkCtr",
   "l107c:buildCtrV", "l107c:buildHoleE", "l107c:buildCtrE", "l107c:buildOpeningSets",
   "l107ChildCylStage2"]

end

public section

theorem l107ChildCylCoreMod2_names_nodup : l107ChildCylCoreMod2.names.Nodup := by
  fast_names_nodup

theorem l107ChildCylCoreMod2_noRand : l107ChildCylCoreMod2.NoRand :=
  Module.noRand_of_check fun _ => rfl

theorem l107ChildCylCoreMod2_copy_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod2.Placed p idx) :
    Meets w p (idx "l107c:copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10) :=
  copy_meets (hpl.get (n := "l107c:copy") (by simp [l107ChildCylCoreMod2]; rfl))

/-- In every placement of `l107ChildCylCoreMod2`, `"l107c:buildOpeningSets"` meets
`l107ChildBuildOpeningSetsSpec w`. -/
theorem l107ChildCylCoreMod2_buildOpeningSets_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod2.Placed p idx) :
    Meets w p (idx "l107c:buildOpeningSets") (l107ChildBuildOpeningSetsSpec w) := by
  have hMark := l107MarkSlice_meets (w := w)
    (hpl.get (n := "l107c:markSlice") (by simp [l107ChildCylCoreMod2]; rfl))
  have hGamma := l107MarkGammaLabs_meets (w := w)
    (hpl.get (n := "l107c:markGammaLabs") (by simp [l107ChildCylCoreMod2]; rfl))
  have hRimPos := l107BuildRimMasksPos_meets
    (hpl.get (n := "l107c:buildRimMasksPos") (by simp [l107ChildCylCoreMod2]; rfl))
    hMark hGamma
  have hRim := l107BuildRimMasks_meets
    (hpl.get (n := "l107c:buildRimMasks") (by simp [l107ChildCylCoreMod2]; rfl))
    hMark hRimPos
  have hCellVE := l107MarkCellVE_meets
    (hpl.get (n := "l107c:markCellVE") (by simp [l107ChildCylCoreMod2]; rfl)) hMark
  have hScanOne := l107ScanOneSurv_meets
    (hpl.get (n := "l107c:scanOneSurv") (by simp [l107ChildCylCoreMod2]; rfl)) hCellVE
  have hScanSurv := l107ScanSurvCells_meets
    (hpl.get (n := "l107c:scanSurvCells") (by simp [l107ChildCylCoreMod2]; rfl)) hScanOne
  have hChkH := l107CheckHole_meets (w := w)
    (hpl.get (n := "l107c:checkHole") (by simp [l107ChildCylCoreMod2]; rfl))
  have hFix := l107FixupInv_meets (w := w)
    (hpl.get (n := "l107c:fixupInv") (by simp [l107ChildCylCoreMod2]; rfl))
  have hHoleV := l107BuildHoleV_meets
    (hpl.get (n := "l107c:buildHoleV") (by simp [l107ChildCylCoreMod2]; rfl)) hChkH hFix
  have hChkC := l107CheckCtr_meets (w := w)
    (hpl.get (n := "l107c:checkCtr") (by simp [l107ChildCylCoreMod2]; rfl))
  have hCtrV := l107BuildCtrV_meets
    (hpl.get (n := "l107c:buildCtrV") (by simp [l107ChildCylCoreMod2]; rfl)) hChkC
  have hHoleE := l107BuildHoleE_meets
    (hpl.get (n := "l107c:buildHoleE") (by simp [l107ChildCylCoreMod2]; rfl)) hChkH hFix
  have hCtrE := l107BuildCtrE_meets
    (hpl.get (n := "l107c:buildCtrE") (by simp [l107ChildCylCoreMod2]; rfl)) hChkC
  exact l107ChildBuildOpeningSets_meets
    (hpl.get (n := "l107c:buildOpeningSets") (by simp [l107ChildCylCoreMod2]; rfl))
    hRim hScanSurv hHoleV hCtrV hHoleE hCtrE

/-- In every placement of `l107ChildCylCoreMod2`, `"l107ChildCylStage2"` meets
`l107ChildCylStage2Spec w` with cost `l107ChildCylStage2Cost`. -/
theorem l107ChildCylCoreMod2_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod2.Placed p idx) :
    Meets w p (idx "l107ChildCylStage2") ((l107ChildCylStage2Spec w).withCost fun s _ =>
      l107ChildCylStage2Cost s.S.graph.n s.S.graph.m (s.d.sph s.o).words.length) :=
  l107ChildCylStage2_meets
    (hpl.get (n := "l107ChildCylStage2") (by simp [l107ChildCylCoreMod2]; rfl))
    (l107ChildCylCoreMod2_buildOpeningSets_meets hpl)
    (l107ChildCylCoreMod2_copy_meets hpl)

end

end MinorDecomp
