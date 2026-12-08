module

public import MinorDecomp.Drivers.GrowTraversalModule
public import MinorDecomp.Drivers.GrowRecord
public import MinorDecomp.Drivers.GrowEmit
public import MinorDecomp.Drivers.GrowScan
public import MinorDecomp.Drivers.GrowNodeSetup
import MinorDecomp.Wram.MemStep
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

def growNodeModule : Module String :=
  ⟨[("growNode", fun i => emitGrowNode (i "growNode.bag") (i "growNode.drawing")),
    ("growNode.bag", fun i => emitGrowCentre (i "growNode.collect") (i "growDrawing.vertices")),
    ("growNode.collect", fun _ => ordCollectMarked),
    ("growNode.drawing", fun i => emitSplitDrawing (i "growNode.restore") (i "growNode.copy")),
    ("growNode.restore", fun i => restoreSplitDrawing (i "growDrawing")),
    ("growNode.copy", fun i => copySplitDrawing (i "growNode.arrayCopy")),
    ("growNode.arrayCopy", fun _ => WordRAM.Std.copy),
    ("growNode.child", fun i => emitGrowChildNode (i "growNode"))]⟩

theorem growNodeModule_names : growNodeModule.names =
    ["growNode", "growNode.bag", "growNode.collect", "growNode.drawing",
      "growNode.restore", "growNode.copy", "growNode.arrayCopy", "growNode.child"] := by rfl

theorem growNodeModule_noRand : growNodeModule.NoRand := by
  unfold growNodeModule
  wram_no_rand

/-- The linked node writer preserves the linear bound of its two streams. -/
theorem growNodeModule_meets {w : ℕ} {p : Program} {i : String → ℕ}
    (h : growNodeModule.Placed p i) (hd : growDrawingModule.Placed p i) :
    Meets w p (i "growNode") ((emitGrowNodeSpec w).withCost
      fun x _ => 90 * x.2.1.length + 427 * (splitDrawingWords x.2.2.2.2.1).length + 580) := by
  have hvertices := growDrawingModule_vertices hd
  have hbag := emitGrowCentre_meets (w := w)
    (h "growNode.bag" (fun j => emitGrowCentre (j "growNode.collect") (j "growDrawing.vertices"))
      (by first | mem_step | simp [growNodeModule]))
    (h "growNode.collect" (fun _ => ordCollectMarked) (by first | mem_step | simp [growNodeModule])) hvertices
  have hrestore := restoreSplitDrawing_meets
    (h "growNode.restore" (fun j => restoreSplitDrawing (j "growDrawing")) (by first | mem_step | simp [growNodeModule]))
    (growDrawingModule_meets (w := w) hd)
  have hcopy := copySplitDrawing_meets (w := w)
    (h "growNode.copy" (fun j => copySplitDrawing (j "growNode.arrayCopy")) (by first | mem_step | simp [growNodeModule]))
    (h "growNode.arrayCopy" (fun _ => WordRAM.Std.copy) (by first | mem_step | simp [growNodeModule]))
  have hemit := emitSplitDrawing_meets
    (h "growNode.drawing" (fun j => emitSplitDrawing (j "growNode.restore") (j "growNode.copy"))
      (by first | mem_step | simp [growNodeModule])) hrestore hcopy
  exact emitGrowNode_meets
    (h "growNode" (fun j => emitGrowNode (j "growNode.bag") (j "growNode.drawing"))
      (by first | mem_step | simp [growNodeModule])) hbag hemit

/-- The procedure Grow of Section 2 and Lemma 5.2. -/
wram_def grow (splitP emitP scanP : ℕ)
    (j, len, labels, x, b, priv, u, context, tail) {
  cfg := mem[context]
  state := mem[context + 1]
  parent := mem[context + 2]
  a := mem[cfg]
  alen := mem[cfg + 1]
  R := mem[cfg + 2]
  h := mem[state]
  count := splitP(a, alen, j, len, x, b, priv, u, R, h)
  childFrame := emitP(j, labels, h, cfg, state, parent)
  tmp := scanP(j, labels, h, count, childFrame)
  return context
}

/-- The Grow entry and its local helpers. The split entry is supplied by
the module for Lemma 5.1. -/
def growProcedureModule (splitEntry : String) : Module String :=
  ⟨[("grow", fun i => grow (i "grow.splitSetup") (i "grow.emit") (i "grow.scan")),
    ("grow.splitSetup", fun i => growSplitSetup (i "grow.split") (i "grow.setup")),
    ("grow.split", fun i => growSplit (i "grow.weights") (i splitEntry)),
    ("grow.weights", fun _ => writeGrowWeights),
    ("grow.setup", fun i => growNodeSetup (i "grow.mark") (i "incBuild") (i "grow.buckets")),
    ("grow.mark", fun i => markGrowCentre (i "grow.markList")),
    ("grow.markList", fun _ => ordMarkList),
    ("grow.buckets", fun i => growBuckets (i "compOff") (i "grow.bucket")),
    ("grow.bucket", fun i => compactBucket (i "grow.vertexPairs") (i "grow.edgePairs") (i "adjBuild")),
    ("grow.vertexPairs", fun _ => emitVertPairs),
    ("grow.edgePairs", fun _ => emitEdgePairs),
    ("grow.emit", fun i => growEmit (i "grow.saveRecord") (i "grow.appendRecord") (i "grow.openFrame")),
    ("grow.saveRecord", fun i => saveGrowRecord (i "growNode")),
    ("grow.appendRecord", fun _ => appendGrowRecord),
    ("grow.openFrame", fun _ => openGrowFrame),
    ("grow.scan", fun i => growScan (i "grow.traverseAt")),
    ("grow.traverseAt", fun i => traverseGrowAt (i "growTraversal"))]⟩

theorem growProcedureModule_noRand (splitEntry : String) : (growProcedureModule splitEntry).NoRand := by
  unfold growProcedureModule
  wram_no_rand

/-- The modules called by Grow, including the shared array operations. -/
def growProcedureModules (splitEntry : String) : List (Module String) :=
  [growProcedureModule splitEntry, growTraversalModule, growChildModule, growNodeModule,
    growDrawingModule, incMod, compOffMod, adjMod, arrayMod]

private theorem growProcedure_inc_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hi : incMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "incBuild") ((incBuildSpec w).withCost fun t _ => incBuildCost t.1.n t.1.m) :=
  incBuild_meets hw
    (hi "incBuild" (fun i => incBuild (i "incCount") (i "prefixSums") (i "incFill"))
      (by first | mem_step | simp [incMod]))
    (incCount_meets hw (hi "incCount" (fun _ => incCount) (by first | mem_step | simp [incMod])))
    (prefixSums_meets (ha "prefixSums" (fun _ => prefixSums) (by first | mem_step | simp [arrayMod])))
    (incFill_meets hw (hi "incFill" (fun _ => incFill) (by first | mem_step | simp [incMod])))

private theorem growProcedure_adj_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (ha : adjMod.Placed p idx) (harr : arrayMod.Placed p idx) :
    Meets w p (idx "adjBuild") ((adjBuildSpec w).withCost fun t _ =>
      adjBuildCost t.1 t.2.1.length) :=
  adjBuild_meets
    (ha "adjBuild" (fun i => adjBuild (i "adjCount") (i "prefixSums") (i "adjFill"))
      (by first | mem_step | simp [adjMod]))
    (adjCount_meets hw (ha "adjCount" (fun _ => adjCount) (by first | mem_step | simp [adjMod])))
    (prefixSums_meets (harr "prefixSums" (fun _ => prefixSums) (by first | mem_step | simp [arrayMod])))
    (adjFill_meets hw (ha "adjFill" (fun _ => adjFill) (by first | mem_step | simp [adjMod])))

private theorem growProcedure_compOff_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (h : compOffMod.Placed p idx) :
    Meets w p (idx "compOff") ((compOffSpec w).withCost fun t _ => compOffCost t.1.n t.1.m) := by
  have hs := compOffScan_meets hw (h "compOffScan" (fun _ => compOffScan) (by first | mem_step | simp [compOffMod]))
  have hb := compOffBfs_meets hw
    (h "compOffBfs" (fun i => compOffBfs (i "compOffScan")) (by first | mem_step | simp [compOffMod])) hs
  have hl := compOffLoop_meets hw
    (h "compOffLoop" (fun i => compOffLoop (i "compOffBfs")) (by first | mem_step | simp [compOffMod])) hb
  exact compOff_meets hw
    (h "compOff" (fun i => compOff (i "compOffLoop")) (by first | mem_step | simp [compOffMod])) hl

/-- The linked Split and local bucket setup at one Grow node. -/
theorem growProcedure_splitSetup_meets {w : ℕ} {p : Program} {idx : String → ℕ} {entry : String}
    {R β L : List ℕ → ℕ} {T : List ℕ → ℕ → ℕ}
    (hw : 1 < 2 ^ w) (h : ∀ m ∈ growProcedureModules entry, m.Placed p idx)
    (hs : Meets w p (idx entry) (splitSpec w R β L T)) :
    Meets w p (idx "grow.splitSetup") ((growSplitSetupSpec w R β L T).withCost
      fun (H, J, X, _, _, _) _ =>
        T H.encode J.size + 135 * J.n + 40 * X.length + incBuildCost J.n J.m +
          growBucketsCost J + growNodeSetupTank J + 600) := by
  have hg := h (growProcedureModule entry) (by first | mem_step | simp [growProcedureModules])
  have ha := h arrayMod (by first | mem_step | simp [growProcedureModules])
  have hadj := growProcedure_adj_meets hw (h adjMod (by first | mem_step | simp [growProcedureModules])) ha
  have hinc := growProcedure_inc_meets hw (h incMod (by first | mem_step | simp [growProcedureModules])) ha
  have hco := growProcedure_compOff_meets hw (h compOffMod (by first | mem_step | simp [growProcedureModules]))
  have hv := emitVertPairs_meets (w := w)
    (hg "grow.vertexPairs" (fun _ => emitVertPairs) (by first | mem_step | simp [growProcedureModule]))
  have he := emitEdgePairs_meets (w := w)
    (hg "grow.edgePairs" (fun _ => emitEdgePairs) (by first | mem_step | simp [growProcedureModule]))
  have hbucket := compactBucket_meets
    (hg "grow.bucket" (fun i => compactBucket (i "grow.vertexPairs") (i "grow.edgePairs") (i "adjBuild"))
      (by first | mem_step | simp [growProcedureModule])) hv he hadj
  have hb := growBuckets_meets
    (hg "grow.buckets" (fun i => growBuckets (i "compOff") (i "grow.bucket"))
      (by first | mem_step | simp [growProcedureModule])) hco hbucket
  have hm := markGrowCentre_meets (w := w)
    (hg "grow.mark" (fun i => markGrowCentre (i "grow.markList")) (by first | mem_step | simp [growProcedureModule]))
    (hg "grow.markList" (fun _ => ordMarkList) (by first | mem_step | simp [growProcedureModule]))
  have hsetup := growNodeSetup_meets
    (hg "grow.setup" (fun i => growNodeSetup (i "grow.mark") (i "incBuild") (i "grow.buckets"))
      (by first | mem_step | simp [growProcedureModule])) hm hinc hb
  have hsplit := growSplit_meets
    (hg "grow.split" (fun i => growSplit (i "grow.weights") (i entry)) (by first | mem_step | simp [growProcedureModule]))
    (hg "grow.weights" (fun _ => writeGrowWeights) (by first | mem_step | simp [growProcedureModule])) hs
  exact growSplitSetup_meets
    (hg "grow.splitSetup" (fun i => growSplitSetup (i "grow.split") (i "grow.setup"))
      (by first | mem_step | simp [growProcedureModule])) hsplit hsetup

/-- The linked node writer and output list update. -/
theorem growProcedure_emit_meets {w : ℕ} {p : Program} {idx : String → ℕ} {entry : String}
    (h : ∀ m ∈ growProcedureModules entry, m.Placed p idx) :
    Meets w p (idx "grow.emit") ((growEmitSpec w).withCost fun x _ =>
      90 * x.graph.n + 427 * (splitDrawingWords x.drawing).length + 1050) := by
  have hg := h (growProcedureModule entry) (by first | mem_step | simp [growProcedureModules])
  have hn := growNodeModule_meets (w := w) (h growNodeModule (by first | mem_step | simp [growProcedureModules]))
    (h growDrawingModule (by first | mem_step | simp [growProcedureModules]))
  have hs := saveGrowRecord_meets
    (hg "grow.saveRecord" (fun i => saveGrowRecord (i "growNode")) (by first | mem_step | simp [growProcedureModule])) hn
  have ha := appendGrowRecord_meets (w := w)
    (hg "grow.appendRecord" (fun _ => appendGrowRecord) (by first | mem_step | simp [growProcedureModule]))
  have hf := openGrowFrame_meets (w := w)
    (hg "grow.openFrame" (fun _ => openGrowFrame) (by first | mem_step | simp [growProcedureModule]))
  exact growEmit_meets
    (hg "grow.emit" (fun i => growEmit (i "grow.saveRecord") (i "grow.appendRecord") (i "grow.openFrame"))
      (by first | mem_step | simp [growProcedureModule])) hs ha hf

/-- The linked scan calls the recursive entry on the prepared components. -/
theorem growProcedure_scan_meets {w capacity mask : ℕ} {p : Program} {idx : String → ℕ} {entry : String}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (h : ∀ m ∈ growProcedureModules entry, m.Placed p idx)
    (hr : ∀ c, Meets w p (idx "grow")
      ((preparedGrowChildCallSpec w (growVisitReady ready cursor c)
        (fun _ h _ ret => cursor (c + 1) h ret)).withCost fun x _ => cost x)) :
    Meets w p (idx "grow.scan") ((growScanSpec w capacity mask ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 260) := by
  have hg := h (growProcedureModule entry) (by first | mem_step | simp [growProcedureModules])
  have ht := growTraversalModule_meets (capacity := capacity)
    (h growTraversalModule (by first | mem_step | simp [growProcedureModules]))
    (h growChildModule (by first | mem_step | simp [growProcedureModules]))
    (h growDrawingModule (by first | mem_step | simp [growProcedureModules])) hr
  have hat := traverseGrowAt_meets
    (hg "grow.traverseAt" (fun i => traverseGrowAt (i "growTraversal")) (by first | mem_step | simp [growProcedureModule])) ht
  exact growScan_meets
    (hg "grow.scan" (fun i => growScan (i "grow.traverseAt")) (by first | mem_step | simp [growProcedureModule])) hat

end MinorDecomp
