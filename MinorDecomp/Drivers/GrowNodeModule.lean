module

public import MinorDecomp.Drivers.GrowDrawingModule
public import MinorDecomp.Drivers.GrowNodeWords

/-!
# Linking Grow node emission

The node writer uses the shared drawing relabeler and the standard array
copy. Both output cursors advance by exactly the length of their records.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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
      (by simp [growNodeModule]))
    (h "growNode.collect" (fun _ => ordCollectMarked) (by simp [growNodeModule])) hvertices
  have hrestore := restoreSplitDrawing_meets
    (h "growNode.restore" (fun j => restoreSplitDrawing (j "growDrawing")) (by simp [growNodeModule]))
    (growDrawingModule_meets (w := w) hd)
  have hcopy := copySplitDrawing_meets (w := w)
    (h "growNode.copy" (fun j => copySplitDrawing (j "growNode.arrayCopy")) (by simp [growNodeModule]))
    (h "growNode.arrayCopy" (fun _ => WordRAM.Std.copy) (by simp [growNodeModule]))
  have hemit := emitSplitDrawing_meets
    (h "growNode.drawing" (fun j => emitSplitDrawing (j "growNode.restore") (j "growNode.copy"))
      (by simp [growNodeModule])) hrestore hcopy
  exact emitGrowNode_meets
    (h "growNode" (fun j => emitGrowNode (j "growNode.bag") (j "growNode.drawing"))
      (by simp [growNodeModule])) hbag hemit

end MinorDecomp
