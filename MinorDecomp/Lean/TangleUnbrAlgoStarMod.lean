module

public import MinorDecomp.Lean.TangleUnbrAlgoStarArrays
public import MinorDecomp.Lean.TangleUnbrAlgoStarBoundary
public import MinorDecomp.Lean.TangleUnbrAlgoStarInstall
public import MinorDecomp.Lean.TangleUnbrAlgoStarFinish
public import MinorDecomp.Lean.TangleUnbrAlgoStarLoop
public import MinorDecomp.Lean.TangleUnbrAlgoStarInit
public import MinorDecomp.Lean.TangleUnbrAlgoStarBuild
public import MinorDecomp.Lean.TangleUnbrAlgoStarAlloc
public import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Linking the labelled star-array initializer

The initialization in Lemma 11.4 reuses the affine star-array builders and
standard slice copying. This module contains the initializer and all its
callees. Its correctness and linear cost follow from their verified contracts.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The labelled tree-array initializer with all its callees. -/
def connChipStarArraysMod : Module String :=
  ⟨[("connChipStarArraysInit", fun idx => connChipStarArraysInit
      (idx "tdsStarArr") (idx "copySlice")),
    ("tdsStarArr", fun idx => tdsStarArr
      (idx "affWrite") (idx "tdsStarNodes") (idx "tdsStarHalves")),
    ("tdsStarNodes", fun idx => tdsStarNodes (idx "affWrite")),
    ("tdsStarHalves", fun idx => tdsStarHalves (idx "affWrite")),
    ("affWrite", fun _ => affWrite),
    ("copySlice", fun _ => copySlice),
    ("connChipStarBoundary", fun idx => connChipStarBoundary (idx "hgComputeBd")),
    ("hgComputeBd", fun idx => hgComputeBd (idx "hgMarkEdge") (idx "hgCollectBd")),
    ("hgMarkEdge", fun _ => hgMarkEdge),
    ("hgCollectBd", fun _ => hgCollectBd),
    ("connChipStarInstall", fun idx => connChipStarInstall (idx "hgAddEdge")
      (idx "hgAddIncList") (idx "sbdMapGlobList") (idx "sbdAddAdhList")),
    ("hgAddEdge", fun _ => hgAddEdge),
    ("hgAddIncList", fun idx => hgAddIncList (idx "hgAddInc")),
    ("hgAddInc", fun _ => hgAddInc),
    ("sbdMapGlobList", fun _ => sbdMapGlobList),
    ("sbdAddAdhList", fun _ => sbdAddAdhList),
    ("connChipStarFinish", fun _ => connChipStarFinish),
    ("connChipStarLoop", fun idx => connChipStarLoop
      (idx "connChipStarBoundary") (idx "connChipStarInstall")),
    ("connChipStarInit", fun idx => connChipStarInit
      (idx "connChipStarArraysInit") (idx "connChipStarLoop") (idx "connChipStarFinish")),
    ("connChipStarBuild", fun idx => connChipStarBuild (idx "connChipStarInit")),
    ("connChipStarAlloc", fun idx => connChipStarAlloc (idx "sbdInit") (idx "connChipStarBuild")),
    ("sbdInit", fun idx => sbdInit (idx "hgInit")),
    ("hgInit", fun _ => hgInit)]⟩

/-- The linked initializer installs the star tree and the original labels
in at most `550 |E| + 60 |V| + 800` steps. -/
theorem connChipStarArraysMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarArraysInit") ((connChipStarArraysSpec w).withCost
      fun x _ => 550 * x.2.2.1.length + 60 * x.2.2.2.length + 800) := by
  have haff := affWrite_meets (w := w)
    (hM.get (n := "affWrite") (by unfold connChipStarArraysMod; wram_module_mem))
  have hnodes := tdsStarNodes_meets (w := w)
    (hM.get (n := "tdsStarNodes") (by unfold connChipStarArraysMod; wram_module_mem)) haff
  have hhalves := tdsStarHalves_meets (w := w)
    (hM.get (n := "tdsStarHalves") (by unfold connChipStarArraysMod; wram_module_mem)) haff
  have harr := tdsStarArr_meets (w := w)
    (hM.get (n := "tdsStarArr") (by unfold connChipStarArraysMod; wram_module_mem))
    haff hnodes hhalves
  have hcopy := copySlice_meets (w := w)
    (hM.get (n := "copySlice") (by unfold connChipStarArraysMod; wram_module_mem))
  exact connChipStarArraysInit_meets
    (hM.get (n := "connChipStarArraysInit")
      (by unfold connChipStarArraysMod; wram_module_mem)) harr hcopy

/-- The same module computes a generic leaf adhesion from its source
hyperedge in at most `220 |V(e)| + 700` steps. -/
theorem connChipStarArraysMod_boundary_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarBoundary") ((connChipStarBoundarySpec w).withCost
      fun x _ => 220 * (x.2.1.toHGraph.inc x.2.2.1).card + 700) := by
  have hmark := hgMarkEdge_meets (w := w)
    (hM.get (n := "hgMarkEdge") (by unfold connChipStarArraysMod; wram_module_mem))
  have hcollect := hgCollectBd_meets (w := w)
    (hM.get (n := "hgCollectBd") (by unfold connChipStarArraysMod; wram_module_mem))
  have hbd := hgComputeBd_meets (w := w)
    (hM.get (n := "hgComputeBd") (by unfold connChipStarArraysMod; wram_module_mem)) hmark hcollect
  exact connChipStarBoundary_meets
    (hM.get (n := "connChipStarBoundary")
      (by unfold connChipStarArraysMod; wram_module_mem)) hbd

/-- The linked installation entry inserts an arena edge and its adhesion,
with the complete label correspondence and cost `400 len + 400`. -/
theorem connChipStarArraysMod_install_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarInstall") ((connChipStarInstallSpec w).withCost
      fun x _ => 400 * x.len + 400) := by
  have he := hgAddEdge_meets (w := w)
    (hM.get (n := "hgAddEdge") (by unfold connChipStarArraysMod; wram_module_mem))
  have hi := hgAddInc_meets (w := w)
    (hM.get (n := "hgAddInc") (by unfold connChipStarArraysMod; wram_module_mem))
  have hil := hgAddIncList_meets (w := w)
    (hM.get (n := "hgAddIncList") (by unfold connChipStarArraysMod; wram_module_mem)) hi
  have hm := sbdMapGlobList_meets (w := w)
    (hM.get (n := "sbdMapGlobList") (by unfold connChipStarArraysMod; wram_module_mem))
  have ha := sbdAddAdhList_meets (w := w)
    (hM.get (n := "sbdAddAdhList") (by unfold connChipStarArraysMod; wram_module_mem))
  exact connChipStarInstall_meets
    (hM.get (n := "connChipStarInstall")
      (by unfold connChipStarArraysMod; wram_module_mem)) he hil hm ha

/-- The final header-writing entry is linked with the initial-star builders. -/
theorem connChipStarArraysMod_finish_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarFinish")
      ((connChipStarFinishSpec w).withCost fun _ _ => 150) :=
  connChipStarFinish_meets
    (hM.get (n := "connChipStarFinish")
      (by unfold connChipStarArraysMod; wram_module_mem))

/-- The linked arena loop computes and installs every initial leaf boundary,
with exact edge, adhesion, cursor, and unchanged-tree invariants. -/
theorem connChipStarArraysMod_loop_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarLoop") ((connChipStarLoopSpec w).withCost
      fun x _ => 2000 * x.src.toHGraph.size + 300) :=
  connChipStarLoop_meets
    (hM.get (n := "connChipStarLoop")
      (by unfold connChipStarArraysMod; wram_module_mem))
    (connChipStarArraysMod_boundary_meets hM) (connChipStarArraysMod_install_meets hM)

/-- The complete initial-star builder is linked with all its verified callees. -/
theorem connChipStarArraysMod_init_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarInit") ((connChipStarInitSpec w).withCost fun x _ =>
      2000 * x.loop.src.toHGraph.size + 550 * x.loop.m + 60 * x.vertexLabels.length + 2300) :=
  connChipStarInit_meets
    (hM.get (n := "connChipStarInit")
      (by unfold connChipStarArraysMod; wram_module_mem))
    (connChipStarArraysMod_meets hM) (connChipStarArraysMod_loop_meets hM)
    (connChipStarArraysMod_finish_meets hM)

/-- The linked semantic star entry returns a valid decomposition of the
original hypergraph with accurate adhesions, in linear time. -/
theorem connChipStarArraysMod_build_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarBuild") ((connChipStarBuildSpec w).withCost fun x _ =>
      2000 * x.2.loop.src.toHGraph.size + 550 * x.2.loop.m + 60 * x.2.vertexLabels.length + 2400) :=
  connChipStarBuild_meets
    (hM.get (n := "connChipStarBuild")
      (by unfold connChipStarArraysMod; wram_module_mem))
    (connChipStarArraysMod_init_meets hM)

/-- The linked fresh-allocation entry returns a valid initial star and the
unused tank with the complete linear cost bound. -/
theorem connChipStarArraysMod_alloc_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hM : connChipStarArraysMod.Placed prog idx) :
    Meets w prog (idx "connChipStarAlloc") ((connChipStarAllocSpec w).withCost fun x _ =>
      2000*x.2.1.loop.src.toHGraph.size + 550*x.2.1.loop.m + 60*x.2.1.vertexLabels.length + 3300) := by
  have hhg := hgInit_meets (w := w)
    (hM.get (n := "hgInit") (by unfold connChipStarArraysMod; wram_module_mem))
  have halloc := sbdInit_meets (w := w)
    (hM.get (n := "sbdInit") (by unfold connChipStarArraysMod; wram_module_mem)) hhg
  exact connChipStarAlloc_meets
    (hM.get (n := "connChipStarAlloc")
      (by unfold connChipStarArraysMod; wram_module_mem)) halloc (connChipStarArraysMod_build_meets hM)

end MinorDecomp
