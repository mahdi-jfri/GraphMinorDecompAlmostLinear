module

public import MinorDecomp.Drivers.GrowChildRun
public import MinorDecomp.Drivers.GrowDrawingModule

/-!
# Linking the Grow child input writers

The entry accepts a component number and the parent bucket arrays. It
uses the same vertex lookup procedure as the drawing module.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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
      (by simp [growChildModule]))
    (h "growChild.ids" (fun _ => writeLocalIds) (by simp [growChildModule]))
    (h "growChild.piece" (fun _ => emitPieceGraph) (by simp [growChildModule]))
  have hgraph := writeBucketChildGraph_meets
    (h "growChild.graph" (fun j => writeBucketChildGraph (j "growChild.graphSlices"))
      (by simp [growChildModule])) hgraphSlices
  have hlabelSlices := writeGrowChildLabels_meets (w := w)
    (h "growChild.labelSlices" (fun j => writeGrowChildLabels (j "growChild.copySlice")
      (j "growDrawing.vertices")) (by simp [growChildModule]))
    (h "growChild.copySlice" (fun _ => WordRAM.Std.copySlice) (by simp [growChildModule]))
    (growDrawingModule_vertices hd)
  have hlabels := writeBucketChildLabels_meets
    (h "growChild.labels" (fun j => writeBucketChildLabels (j "growChild.labelSlices"))
      (by simp [growChildModule])) hlabelSlices
  have hinitLists := initGrowChild_meets (w := w)
    (h "growChild.initLists" (fun j => initGrowChild (j "growChild.range") (j "growChild.fill"))
      (by simp [growChildModule]))
    (h "growChild.range" (fun _ => ordInitRange) (by simp [growChildModule]))
    (h "growChild.fill" (fun _ => WordRAM.Std.fill) (by simp [growChildModule]))
  have hinit := initBucketGrowChild_meets
    (h "growChild.init" (fun j => initBucketGrowChild (j "growChild.initLists"))
      (by simp [growChildModule])) hinitLists
  have hprepare := prepareGrowChild_meets
    (h "growChild.prepare" (fun j => prepareGrowChild (j "growChild.graph")
      (j "growChild.labels") (j "growChild.init")) (by simp [growChildModule]))
    hgraph hlabels hinit
  have hat := prepareGrowChildAt_meets
    (h "growChild.at" (fun j => prepareGrowChildAt (j "growChild.prepare"))
      (by simp [growChildModule])) hprepare
  exact prepareBucketGrowChild_meets
    (h "growChild" (fun j => prepareBucketGrowChild (j "growChild.at"))
      (by simp [growChildModule])) hat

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
    (h "growChild.call" (fun j => callPreparedGrowChild (j "grow")) (by simp [growChildModule])) hg
  have hrun := runBucketGrowChild_meets
    (h "growChild.run" (fun j => runBucketGrowChild (j "growChild") (j "growChild.call"))
      (by simp [growChildModule])) (growChildModule_meets h hd) hcall
  exact visitBucketGrowChild_meets
    (h "growChild.visit" (fun j => visitBucketGrowChild (j "growChild.run") (j "growChild.fill"))
      (by simp [growChildModule]))
    (h "growChild.fill" (fun _ => WordRAM.Std.fill) (by simp [growChildModule])) hrun

end MinorDecomp
