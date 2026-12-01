module

public import MinorDecomp.Drivers.GrowProcedure
public import MinorDecomp.Drivers.GrowNodeModule

/-!
# Linking the stages of Grow

Use the shared adjacency and component modules to prepare a node.
The node writer and child traversal then use the same linked entries as
the recursive procedure.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- The modules called by Grow, including the shared array operations. -/
def growProcedureModules (splitEntry : String) : List (Module String) :=
  [growProcedureModule splitEntry, growTraversalModule, growChildModule, growNodeModule,
    growDrawingModule, incMod, compOffMod, adjMod, arrayMod]

private theorem growProcedure_inc_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hi : incMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "incBuild") ((incBuildSpec w).withCost fun t _ => incBuildCost t.1.n t.1.m) :=
  incBuild_meets hw
    (hi "incBuild" (fun i => incBuild (i "incCount") (i "prefixSums") (i "incFill"))
      (by simp [incMod]))
    (incCount_meets hw (hi "incCount" (fun _ => incCount) (by simp [incMod])))
    (prefixSums_meets (ha "prefixSums" (fun _ => prefixSums) (by simp [arrayMod])))
    (incFill_meets hw (hi "incFill" (fun _ => incFill) (by simp [incMod])))

private theorem growProcedure_adj_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (ha : adjMod.Placed p idx) (harr : arrayMod.Placed p idx) :
    Meets w p (idx "adjBuild") ((adjBuildSpec w).withCost fun t _ =>
      adjBuildCost t.1 t.2.1.length) :=
  adjBuild_meets
    (ha "adjBuild" (fun i => adjBuild (i "adjCount") (i "prefixSums") (i "adjFill"))
      (by simp [adjMod]))
    (adjCount_meets hw (ha "adjCount" (fun _ => adjCount) (by simp [adjMod])))
    (prefixSums_meets (harr "prefixSums" (fun _ => prefixSums) (by simp [arrayMod])))
    (adjFill_meets hw (ha "adjFill" (fun _ => adjFill) (by simp [adjMod])))

private theorem growProcedure_compOff_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (h : compOffMod.Placed p idx) :
    Meets w p (idx "compOff") ((compOffSpec w).withCost fun t _ => compOffCost t.1.n t.1.m) := by
  have hs := compOffScan_meets hw (h "compOffScan" (fun _ => compOffScan) (by simp [compOffMod]))
  have hb := compOffBfs_meets hw
    (h "compOffBfs" (fun i => compOffBfs (i "compOffScan")) (by simp [compOffMod])) hs
  have hl := compOffLoop_meets hw
    (h "compOffLoop" (fun i => compOffLoop (i "compOffBfs")) (by simp [compOffMod])) hb
  exact compOff_meets hw
    (h "compOff" (fun i => compOff (i "compOffLoop")) (by simp [compOffMod])) hl

/-- The linked Split and local bucket setup at one Grow node. -/
theorem growProcedure_splitSetup_meets {w : ℕ} {p : Program} {idx : String → ℕ} {entry : String}
    {R β L : List ℕ → ℕ} {T : List ℕ → ℕ → ℕ}
    (hw : 1 < 2 ^ w) (h : ∀ m ∈ growProcedureModules entry, m.Placed p idx)
    (hs : Meets w p (idx entry) (splitSpec w R β L T)) :
    Meets w p (idx "grow.splitSetup") ((growSplitSetupSpec w R β L T).withCost
      fun (H, J, X, _, _, _) _ =>
        T H.encode J.size + 135 * J.n + 40 * X.length + incBuildCost J.n J.m +
          growBucketsCost J + growNodeSetupTank J + 600) := by
  have hg := h (growProcedureModule entry) (by simp [growProcedureModules])
  have ha := h arrayMod (by simp [growProcedureModules])
  have hadj := growProcedure_adj_meets hw (h adjMod (by simp [growProcedureModules])) ha
  have hinc := growProcedure_inc_meets hw (h incMod (by simp [growProcedureModules])) ha
  have hco := growProcedure_compOff_meets hw (h compOffMod (by simp [growProcedureModules]))
  have hv := emitVertPairs_meets (w := w)
    (hg "grow.vertexPairs" (fun _ => emitVertPairs) (by simp [growProcedureModule]))
  have he := emitEdgePairs_meets (w := w)
    (hg "grow.edgePairs" (fun _ => emitEdgePairs) (by simp [growProcedureModule]))
  have hbucket := compactBucket_meets
    (hg "grow.bucket" (fun i => compactBucket (i "grow.vertexPairs") (i "grow.edgePairs") (i "adjBuild"))
      (by simp [growProcedureModule])) hv he hadj
  have hb := growBuckets_meets
    (hg "grow.buckets" (fun i => growBuckets (i "compOff") (i "grow.bucket"))
      (by simp [growProcedureModule])) hco hbucket
  have hm := markGrowCentre_meets (w := w)
    (hg "grow.mark" (fun i => markGrowCentre (i "grow.markList")) (by simp [growProcedureModule]))
    (hg "grow.markList" (fun _ => ordMarkList) (by simp [growProcedureModule]))
  have hsetup := growNodeSetup_meets
    (hg "grow.setup" (fun i => growNodeSetup (i "grow.mark") (i "incBuild") (i "grow.buckets"))
      (by simp [growProcedureModule])) hm hinc hb
  have hsplit := growSplit_meets
    (hg "grow.split" (fun i => growSplit (i "grow.weights") (i entry)) (by simp [growProcedureModule]))
    (hg "grow.weights" (fun _ => writeGrowWeights) (by simp [growProcedureModule])) hs
  exact growSplitSetup_meets
    (hg "grow.splitSetup" (fun i => growSplitSetup (i "grow.split") (i "grow.setup"))
      (by simp [growProcedureModule])) hsplit hsetup

/-- The linked node writer and output list update. -/
theorem growProcedure_emit_meets {w : ℕ} {p : Program} {idx : String → ℕ} {entry : String}
    (h : ∀ m ∈ growProcedureModules entry, m.Placed p idx) :
    Meets w p (idx "grow.emit") ((growEmitSpec w).withCost fun x _ =>
      90 * x.graph.n + 427 * (splitDrawingWords x.drawing).length + 1050) := by
  have hg := h (growProcedureModule entry) (by simp [growProcedureModules])
  have hn := growNodeModule_meets (w := w) (h growNodeModule (by simp [growProcedureModules]))
    (h growDrawingModule (by simp [growProcedureModules]))
  have hs := saveGrowRecord_meets
    (hg "grow.saveRecord" (fun i => saveGrowRecord (i "growNode")) (by simp [growProcedureModule])) hn
  have ha := appendGrowRecord_meets (w := w)
    (hg "grow.appendRecord" (fun _ => appendGrowRecord) (by simp [growProcedureModule]))
  have hf := openGrowFrame_meets (w := w)
    (hg "grow.openFrame" (fun _ => openGrowFrame) (by simp [growProcedureModule]))
  exact growEmit_meets
    (hg "grow.emit" (fun i => growEmit (i "grow.saveRecord") (i "grow.appendRecord") (i "grow.openFrame"))
      (by simp [growProcedureModule])) hs ha hf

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
  have hg := h (growProcedureModule entry) (by simp [growProcedureModules])
  have ht := growTraversalModule_meets (capacity := capacity)
    (h growTraversalModule (by simp [growProcedureModules]))
    (h growChildModule (by simp [growProcedureModules]))
    (h growDrawingModule (by simp [growProcedureModules])) hr
  have hat := traverseGrowAt_meets
    (hg "grow.traverseAt" (fun i => traverseGrowAt (i "growTraversal")) (by simp [growProcedureModule])) ht
  exact growScan_meets
    (hg "grow.scan" (fun i => growScan (i "grow.traverseAt")) (by simp [growProcedureModule])) hat

end MinorDecomp
