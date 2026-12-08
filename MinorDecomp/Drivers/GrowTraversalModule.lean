module

public import MinorDecomp.Drivers.GrowDrawingWords
public import WordRAM.Module
public import MinorDecomp.Drivers.GrowChildRun
public import MinorDecomp.Drivers.GrowTraversal
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

@[expose] public section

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
  h "growDrawing.vertices" (fun _ => restoreGrowVertices) (by first | mem_step | simp [growDrawingModule])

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
      (by first | mem_step | simp [growDrawingModule]))
      (h.get (n := "growDrawing.vertices") (b := fun _ => restoreGrowVertices)
      (by first | mem_step | simp [growDrawingModule]))
  have hbase : Meets w p (i "growDrawing.base") ((restoreGrowBaseSpec w).withCost
      fun x _ => 65 * x.2.F + 90) :=
    restoreGrowBase_meets (w := w)
      (h.get (n := "growDrawing.base")
        (b := fun j => restoreGrowBase (j "growDrawing.flags"))
      (by first | mem_step | simp [growDrawingModule]))
      (h.get (n := "growDrawing.flags") (b := fun _ => restoreGrowFlagLabels)
      (by first | mem_step | simp [growDrawingModule]))
  have hfront := restoreGrowVortexFront_meets (h.get (n := "growDrawing.front")
    (b := fun j => restoreGrowVortexFront (j "growDrawing.record"))
      (by first | mem_step | simp [growDrawingModule])) hr
  have hbody := restoreGrowBagBody_meets (h.get (n := "growDrawing.bagBody")
    (b := fun j => restoreGrowBagBody (j "growDrawing.record") (j "growDrawing.bagBody"))
      (by first | mem_step | simp [growDrawingModule])) hr
  have hbags := restoreGrowBags_meets (h.get (n := "growDrawing.bags")
    (b := fun j => restoreGrowBags (j "growDrawing.bagBody"))
      (by first | mem_step | simp [growDrawingModule])) hbody
  have hvortex := restoreGrowVortex_meets (h.get (n := "growDrawing.vortex")
    (b := fun j => restoreGrowVortex (j "growDrawing.front") (j "growDrawing.bags"))
      (by first | mem_step | simp [growDrawingModule])) hfront hbags
  have hlist := restoreGrowVortexList_meets (h.get (n := "growDrawing.vortexList")
    (b := fun j => restoreGrowVortexList (j "growDrawing.vortex") (j "growDrawing.vortexList"))
      (by first | mem_step | simp [growDrawingModule])) hvortex
  exact restoreGrowDrawing_meets (h.get (n := "growDrawing")
    (b := fun j => restoreGrowDrawing (j "growDrawing.record") (j "growDrawing.base") (j "growDrawing.vortexList"))
      (by first | mem_step | simp [growDrawingModule])) hr hbase hlist

def growChildModule : Module String :=
  ⟨[("growChild", fun i => prepareBucketGrowChild (i "growChild.at")),
    ("growChild.at", fun i => prepareGrowChildAt (i "growChild.prepare")),
    ("growChild.prepare", fun i => prepareGrowChild (i "growChild.graph")
      (i "growChild.labels") (i "growChild.init")),
    ("growChild.graph", fun i => writeBucketChildGraph (i "growChild.graphSlices")),
    ("growChild.graphSlices", fun i => writeGrowChildGraph (i "growChild.ids") (i "growChild.piece")),
    ("growChild.ids", fun _ => writeLocalIds),
    ("growChild.piece", fun _ => emitPieceGraph),
    ("growChild.labels", fun i => writeBucketChildLabels (i "growChild.labelSlices")),
    ("growChild.labelSlices", fun i => writeGrowChildLabels (i "growChild.copySlice")
      (i "growDrawing.vertices")),
    ("growChild.copySlice", fun _ => WordRAM.Std.copySlice),
    ("growChild.init", fun i => initBucketGrowChild (i "growChild.initLists")),
    ("growChild.initLists", fun i => initGrowChild (i "growChild.range") (i "growChild.fill")),
    ("growChild.range", fun _ => ordInitRange),
    ("growChild.fill", fun _ => WordRAM.Std.fill),
    ("growChild.clear", fun i => clearGrowChildInputs (i "growChild.fill")),
    ("growChild.call", fun i => callPreparedGrowChild (i "grow")),
    ("growChild.run", fun i => runBucketGrowChild (i "growChild") (i "growChild.call")),
    ("growChild.visit", fun i => visitBucketGrowChild (i "growChild.run") (i "growChild.fill"))]⟩

theorem growChildModule_names : growChildModule.names =
    ["growChild", "growChild.at", "growChild.prepare", "growChild.graph",
      "growChild.graphSlices", "growChild.ids", "growChild.piece",
      "growChild.labels", "growChild.labelSlices", "growChild.copySlice",
      "growChild.init", "growChild.initLists", "growChild.range", "growChild.fill",
      "growChild.clear", "growChild.call", "growChild.run", "growChild.visit"] := by rfl

theorem growChildModule_noRand : growChildModule.NoRand := by
  unfold growChildModule
  wram_no_rand

/-- The linked entry builds the inputs of one recursive call. -/
theorem growChildModule_meets {w : ℕ} {p : Program} {i : String → ℕ}
    (h : growChildModule.Placed p i) (hd : growDrawingModule.Placed p i) :
    Meets w p (i "growChild") ((prepareBucketGrowChildSpec w).withCost
      fun ⟨J, _, L, N, count, c, _, _⟩ _ =>
        136 * ((N c).length + (pieceVerts L J.n count c).length) +
          80 * (pieceEdgeIds J L count c).length + 1000) := by
  have hgraphSlices := writeGrowChildGraph_meets (w := w)
    (h "growChild.graphSlices" (fun j => writeGrowChildGraph (j "growChild.ids") (j "growChild.piece"))
      (by first | mem_step | simp [growChildModule]))
    (h "growChild.ids" (fun _ => writeLocalIds) (by first | mem_step | simp [growChildModule]))
    (h "growChild.piece" (fun _ => emitPieceGraph) (by first | mem_step | simp [growChildModule]))
  have hgraph := writeBucketChildGraph_meets
    (h "growChild.graph" (fun j => writeBucketChildGraph (j "growChild.graphSlices"))
      (by first | mem_step | simp [growChildModule])) hgraphSlices
  have hlabelSlices := writeGrowChildLabels_meets (w := w)
    (h "growChild.labelSlices" (fun j => writeGrowChildLabels (j "growChild.copySlice")
      (j "growDrawing.vertices")) (by first | mem_step | simp [growChildModule]))
    (h "growChild.copySlice" (fun _ => WordRAM.Std.copySlice) (by first | mem_step | simp [growChildModule]))
    (growDrawingModule_vertices hd)
  have hlabels := writeBucketChildLabels_meets
    (h "growChild.labels" (fun j => writeBucketChildLabels (j "growChild.labelSlices"))
      (by first | mem_step | simp [growChildModule])) hlabelSlices
  have hinitLists := initGrowChild_meets (w := w)
    (h "growChild.initLists" (fun j => initGrowChild (j "growChild.range") (j "growChild.fill"))
      (by first | mem_step | simp [growChildModule]))
    (h "growChild.range" (fun _ => ordInitRange) (by first | mem_step | simp [growChildModule]))
    (h "growChild.fill" (fun _ => WordRAM.Std.fill) (by first | mem_step | simp [growChildModule]))
  have hinit := initBucketGrowChild_meets
    (h "growChild.init" (fun j => initBucketGrowChild (j "growChild.initLists"))
      (by first | mem_step | simp [growChildModule])) hinitLists
  have hprepare := prepareGrowChild_meets
    (h "growChild.prepare" (fun j => prepareGrowChild (j "growChild.graph")
      (j "growChild.labels") (j "growChild.init")) (by first | mem_step | simp [growChildModule]))
    hgraph hlabels hinit
  have hat := prepareGrowChildAt_meets
    (h "growChild.at" (fun j => prepareGrowChildAt (j "growChild.prepare"))
      (by first | mem_step | simp [growChildModule])) hprepare
  exact prepareBucketGrowChild_meets
    (h "growChild" (fun j => prepareBucketGrowChild (j "growChild.at"))
      (by first | mem_step | simp [growChildModule])) hat

/-- The linked visitor prepares one child, calls Grow, and restores the child
input workspace. Its cost is the Grow call cost plus linear traversal work. -/
theorem growChildModule_visit_meets {w : ℕ} {p : Program} {i : String → ℕ}
    {before : GrowChildInput → ℕ → ℕ → Assn} {after : GrowChildInput → ℕ → ℕ → ℕ → Assn}
    {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (h : growChildModule.Placed p i) (hd : growDrawingModule.Placed p i)
    (hg : Meets w p (i "grow") ((preparedGrowChildCallSpec w before after).withCost
      fun x _ => cost x)) :
    Meets w p (i "growChild.visit") ((visitBucketGrowChildSpec w before after).withCost
      fun ⟨J, _, L, N, count, c, _, labels⟩ _ =>
        let V := pieceVerts L J.n count c
        let b := (N c).length
        let u := V.length
        let m := (pieceEdgeIds J L count c).length
        136 * (b + u) + 80 * m + 1280 + 14 * growChildInputWords b u m +
          cost (bucketPieceGraph J L N count c, (N c ++ V).map (fun v => labels.getD v 0), b, u)) := by
  have hcall := callPreparedGrowChild_meets
    (h "growChild.call" (fun j => callPreparedGrowChild (j "grow")) (by first | mem_step | simp [growChildModule])) hg
  have hrun := runBucketGrowChild_meets
    (h "growChild.run" (fun j => runBucketGrowChild (j "growChild") (j "growChild.call"))
      (by first | mem_step | simp [growChildModule])) (growChildModule_meets h hd) hcall
  exact visitBucketGrowChild_meets
    (h "growChild.visit" (fun j => visitBucketGrowChild (j "growChild.run") (j "growChild.fill"))
      (by first | mem_step | simp [growChildModule]))
    (h "growChild.fill" (fun _ => WordRAM.Std.fill) (by first | mem_step | simp [growChildModule])) hrun

def growTraversalModule : Module String :=
  ⟨[("growTraversal", fun i => traverseGrowChildren (i "growTraversal.visit")),
    ("growTraversal.visit", fun i => visitGrowChildInBuffer (i "growTraversal.size")
      (i "growChild.visit")),
    ("growTraversal.size", fun _ => growChildSize)]⟩

theorem growTraversalModule_noRand : growTraversalModule.NoRand := by
  unfold growTraversalModule
  wram_no_rand

/-- Link the child traversal to the recursive entry of Grow. The caller
supplies the entry proof for each child with the facts of that child. -/
theorem growTraversalModule_meets {w capacity : ℕ} {p : Program} {i : String → ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (ht : growTraversalModule.Placed p i) (hc : growChildModule.Placed p i)
    (hd : growDrawingModule.Placed p i)
    (hg : ∀ c, Meets w p (i "grow")
      ((preparedGrowChildCallSpec w (growVisitReady ready cursor c)
        (fun _ h _ ret => cursor (c + 1) h ret)).withCost fun x _ => cost x)) :
    Meets w p (i "growTraversal") ((traverseGrowChildrenSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 40) := by
  have hsize := growChildSize_meets (w := w)
    (ht "growTraversal.size" (fun _ => growChildSize) (by first | mem_step | simp [growTraversalModule]))
  refine traverseGrowChildren_meets
    (ht "growTraversal" (fun j => traverseGrowChildren (j "growTraversal.visit"))
      (by first | mem_step | simp [growTraversalModule])) ?_
  intro c
  have hv := visitGrowChildInBuffer_meets (capacity := capacity)
    (ht "growTraversal.visit" (fun j => visitGrowChildInBuffer (j "growTraversal.size")
      (j "growChild.visit")) (by first | mem_step | simp [growTraversalModule]))
    hsize (growChildModule_visit_meets hc hd (hg c))
  refine hv.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  unfold growVisitAtSpec Spec.withCost
  dsimp only
  rw [mul_assoc]
  exact (Assn.pure_mul_le.mpr fun _ => le_rfl).trans (Assn.le_mul_gc _)

end MinorDecomp
