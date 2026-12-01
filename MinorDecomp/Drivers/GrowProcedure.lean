module

public import MinorDecomp.Drivers.GrowEmit
public import MinorDecomp.Drivers.GrowScan
public import MinorDecomp.Drivers.GrowSplitSetup
public import MinorDecomp.Drivers.GrowTraversalModule
import WordRAM.Syntax

/-!
# The recursive Grow entry

The context names the target configuration, shared output state, and
parent bag. The local call splits its graph, emits that bag, and then
visits the component buckets. The child visitor calls the same entry.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Std MinorDecomp.Wram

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

end MinorDecomp
