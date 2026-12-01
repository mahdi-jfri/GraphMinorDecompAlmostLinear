module

public import MinorDecomp.Drivers.GrowDrawingWords
public import WordRAM.Module

/-!
# Linking the drawing relabeling procedures

The same entry can be linked into each recursive call. It reads both the
drawing and the vertex lookup table at runtime.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Procedures used to restore the vertex labels of the Split drawing. -/
def growDrawingModule : Module String :=
  ⟨[("growDrawing", fun i => restoreGrowDrawing (i "growDrawing.record")
      (i "growDrawing.base") (i "growDrawing.vortexList")),
    ("growDrawing.record", fun i => restoreGrowRecords (i "growDrawing.vertices")),
    ("growDrawing.vertices", fun _ => restoreGrowVertices),
    ("growDrawing.base", fun i => restoreGrowBase (i "growDrawing.flags")),
    ("growDrawing.flags", fun _ => restoreGrowFlagLabels),
    ("growDrawing.vortexList", fun i => restoreGrowVortexList
      (i "growDrawing.vortex") (i "growDrawing.vortexList")),
    ("growDrawing.vortex", fun i => restoreGrowVortex (i "growDrawing.front") (i "growDrawing.bags")),
    ("growDrawing.front", fun i => restoreGrowVortexFront (i "growDrawing.record")),
    ("growDrawing.bags", fun i => restoreGrowBags (i "growDrawing.bagBody")),
    ("growDrawing.bagBody", fun i => restoreGrowBagBody (i "growDrawing.record") (i "growDrawing.bagBody"))]⟩

theorem growDrawingModule_names : growDrawingModule.names =
    ["growDrawing", "growDrawing.record", "growDrawing.vertices", "growDrawing.base",
      "growDrawing.flags", "growDrawing.vortexList", "growDrawing.vortex", "growDrawing.front",
      "growDrawing.bags", "growDrawing.bagBody"] := by
  unfold growDrawingModule
  rfl

theorem growDrawingModule_noRand : growDrawingModule.NoRand := by
  unfold growDrawingModule
  wram_no_rand

theorem growDrawingModule_vertices {p : Program} {i : String → ℕ}
    (h : growDrawingModule.Placed p i) :
    p.procs[i "growDrawing.vertices"]? = some restoreGrowVertices :=
  h "growDrawing.vertices" (fun _ => restoreGrowVertices) (by simp [growDrawingModule])

/-- The linked entry has the same linear bound in any program that places the module. -/
theorem growDrawingModule_meets {w : ℕ} {p : Program} {i : String → ℕ}
    (h : growDrawingModule.Placed p i) :
    Meets w p (i "growDrawing") ((restoreGrowDrawingSpec w).withCost
      fun x _ => 410 * x.2.encode.length + 250) := by
  have hr : Meets w p (i "growDrawing.record") ((restoreGrowRecordsSpec w).withCost
      fun x _ => 45 * x.2.1.length + 65) :=
    restoreGrowRecords_meets (w := w)
      (h.get (n := "growDrawing.record")
        (b := fun j => restoreGrowRecords (j "growDrawing.vertices"))
      (by simp [growDrawingModule]))
      (h.get (n := "growDrawing.vertices") (b := fun _ => restoreGrowVertices)
      (by simp [growDrawingModule]))
  have hbase : Meets w p (i "growDrawing.base") ((restoreGrowBaseSpec w).withCost
      fun x _ => 65 * x.2.F + 90) :=
    restoreGrowBase_meets (w := w)
      (h.get (n := "growDrawing.base")
        (b := fun j => restoreGrowBase (j "growDrawing.flags"))
      (by simp [growDrawingModule]))
      (h.get (n := "growDrawing.flags") (b := fun _ => restoreGrowFlagLabels)
      (by simp [growDrawingModule]))
  have hfront := restoreGrowVortexFront_meets (h.get (n := "growDrawing.front")
    (b := fun j => restoreGrowVortexFront (j "growDrawing.record"))
      (by simp [growDrawingModule])) hr
  have hbody := restoreGrowBagBody_meets (h.get (n := "growDrawing.bagBody")
    (b := fun j => restoreGrowBagBody (j "growDrawing.record") (j "growDrawing.bagBody"))
      (by simp [growDrawingModule])) hr
  have hbags := restoreGrowBags_meets (h.get (n := "growDrawing.bags")
    (b := fun j => restoreGrowBags (j "growDrawing.bagBody"))
      (by simp [growDrawingModule])) hbody
  have hvortex := restoreGrowVortex_meets (h.get (n := "growDrawing.vortex")
    (b := fun j => restoreGrowVortex (j "growDrawing.front") (j "growDrawing.bags"))
      (by simp [growDrawingModule])) hfront hbags
  have hlist := restoreGrowVortexList_meets (h.get (n := "growDrawing.vortexList")
    (b := fun j => restoreGrowVortexList (j "growDrawing.vortex") (j "growDrawing.vortexList"))
      (by simp [growDrawingModule])) hvortex
  exact restoreGrowDrawing_meets (h.get (n := "growDrawing")
    (b := fun j => restoreGrowDrawing (j "growDrawing.record") (j "growDrawing.base") (j "growDrawing.vortexList"))
      (by simp [growDrawingModule])) hr hbase hlist

end MinorDecomp
