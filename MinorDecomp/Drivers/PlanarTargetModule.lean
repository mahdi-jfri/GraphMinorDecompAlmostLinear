module

public import MinorDecomp.Drivers.PlanarTargetInput

/-!
# Linking the planarity test for Decompose

Place the target reader, incidence builder, and planarity routines in
one host so the driver can call the test directly on its input.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Planarity

/-- Entries for the encoded target test and its incidence preparation. -/
def planarTargetModule : Module String :=
  ⟨[("targetPlanarity", fun i => testPlanarTargetInput (i "targetPlanarity.build")
      (i "targetPlanarity.flag")),
    ("targetPlanarity.flag", fun i => planarTarget (i "planarityEntry")),
    ("targetPlanarity.build", fun i => buildPlanarIncidence (i "targetPlanarity.double")
      (i "targetPlanarity.indices") (i "adjBuild")),
    ("targetPlanarity.double", fun _ => doubleEdges),
    ("targetPlanarity.indices", fun _ => writePlanarEdgeIndices)]⟩

/-- All routines required by the target planarity entry. -/
def planarTargetModules : List (Module String) :=
  planarTargetModule :: adjMod :: planarityModules

theorem planarTargetModules_names_nodup : (linkNames planarTargetModules).Nodup :=
  nodup_of_check (by decide)

/-- The encoded target test in any program that places its routines. -/
theorem planarTargetModule_meets {w : ℕ} {p : Program} {i : String → ℕ}
    (hw : 1 < 2 ^ w) (h : ∀ m ∈ planarTargetModules, m.Placed p i) :
    Meets w p (i "targetPlanarity") ((testPlanarTargetInputSpec w).withCost fun x _ =>
      8300 * (x.1.n + x.1.m + 1)) := by
  have entry := h planarTargetModule (by simp [planarTargetModules])
  have adj := h adjMod (by simp [planarTargetModules])
  have arr := h arrayMod (by simp [planarTargetModules, planarityModules])
  have hplan := planarity_meets_placed w
    (h planarityEntryMod (by simp [planarTargetModules, planarityModules])) arr
    (h bucketMod (by simp [planarTargetModules, planarityModules]))
    (h dfsOrientMod (by simp [planarTargetModules, planarityModules]))
    (h lowptMod (by simp [planarTargetModules, planarityModules]))
    (h solverMod (by simp [planarTargetModules, planarityModules]))
    (h embedMod (by simp [planarTargetModules, planarityModules]))
  have hflag := planarTarget_meets
    (entry "targetPlanarity.flag" (fun j => planarTarget (j "planarityEntry"))
      (by simp [planarTargetModule])) hplan
  have hd := doubleEdges_meets (w := w)
    (entry "targetPlanarity.double" (fun _ => doubleEdges) (by simp [planarTargetModule]))
  have hi := writePlanarEdgeIndices_meets (w := w)
    (entry "targetPlanarity.indices" (fun _ => writePlanarEdgeIndices) (by simp [planarTargetModule]))
  have ha := adjBuild_meets
    (adj "adjBuild" (fun j => adjBuild (j "adjCount") (j "prefixSums") (j "adjFill"))
      (by simp [adjMod]))
    (adjCount_meets hw (adj "adjCount" (fun _ => adjCount) (by simp [adjMod])))
    (prefixSums_meets (arr "prefixSums" (fun _ => prefixSums) (by simp [arrayMod])))
    (adjFill_meets hw (adj "adjFill" (fun _ => adjFill) (by simp [adjMod])))
  have hb := buildPlanarIncidence_meets
    (entry "targetPlanarity.build" (fun j => buildPlanarIncidence (j "targetPlanarity.double")
      (j "targetPlanarity.indices") (j "adjBuild")) (by simp [planarTargetModule])) hd hi ha
  exact testPlanarTargetInput_meets
    (entry "targetPlanarity" (fun j => testPlanarTargetInput (j "targetPlanarity.build")
      (j "targetPlanarity.flag")) (by simp [planarTargetModule])) hb hflag

end MinorDecomp
