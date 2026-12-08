module

public import MinorDecomp.Wram.Module
public import WordRAM.Std.Array
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Pre-wired `Placed → Meets` bundles for standard and `Wram` library modules (`StdLink`)

Instead of re-wiring the internal helper procedures of `arrayMod`, `adjMod`, `bfsMod`, `incMod`,
`compMod`, `compOffMod`, `inducedMod`, `simpleShadowMod`, and `wramGraphMod` in dozens of
downstream module files, this file proves each top-level `Placed → Meets` entry point once using
`get_proc` (`O(1)`-node lookup).
-/

@[expose] public section

namespace MinorDecomp.Wram

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## `WordRAM.Std.arrayMod` -/

theorem arrayMod_copy_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h : arrayMod.Placed p idx) :
    Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10) :=
  copy_meets (w := w) (get_proc h "copy")

theorem arrayMod_copyDown_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h : arrayMod.Placed p idx) :
    Meets w p (idx "copyDown") ((copyDownSpec w).withCost fun x _ => 20 * x.2.2 + 10) :=
  copyDown_meets (w := w) (get_proc h "copyDown")

theorem arrayMod_fill_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h : arrayMod.Placed p idx) :
    Meets w p (idx "fill") ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10) :=
  fill_meets (w := w) (get_proc h "fill")

theorem arrayMod_prefixSums_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h : arrayMod.Placed p idx) :
    Meets w p (idx "prefixSums") ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15) :=
  prefixSums_meets (w := w) (get_proc h "prefixSums")

theorem arrayMod_copySlice_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h : arrayMod.Placed p idx) :
    Meets w p (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15) :=
  copySlice_meets (w := w) (get_proc h "copySlice")

/-! ## `WordRAM.Std.adjMod` and `WordRAM.Std.bfsMod` -/

theorem adjMod_adjBuild_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (harr : arrayMod.Placed p idx) (hadj : adjMod.Placed p idx) :
    Meets w p (idx "adjBuild") ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length) :=
  adjBuild_meets (get_proc hadj "adjBuild")
    (adjCount_meets hw1 (get_proc hadj "adjCount"))
    (arrayMod_prefixSums_meets harr)
    (adjFill_meets hw1 (get_proc hadj "adjFill"))

theorem bfsMod_bfs_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hbfs : bfsMod.Placed p idx) :
    Meets w p (idx "bfs") ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)) :=
  bfs_meets (w := w) (get_proc hbfs "bfs")
    (bfsScan_meets (w := w) (get_proc hbfs "bfsScan"))

/-! ## `MinorDecomp.Wram` graph modules (`incMod`, `compMod`, `compOffMod`, `inducedMod`, `simpleShadowMod`) -/

theorem incMod_incBuild_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (harr : arrayMod.Placed p idx) (hinc : incMod.Placed p idx) :
    Meets w p (idx "incBuild") ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m) :=
  incBuild_meets hw1 (get_proc hinc "incBuild")
    (incCount_meets hw1 (get_proc hinc "incCount"))
    (arrayMod_prefixSums_meets harr)
    (incFill_meets hw1 (get_proc hinc "incFill"))

theorem compMod_components_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hcomp : compMod.Placed p idx) :
    Meets w p (idx "components") ((componentsSpec w).withCost fun x _ => componentsCost x.1.n x.1.m) :=
  components_meets hw1 (get_proc hcomp "components")
    (compScan_meets (get_proc hcomp "compScan"))

theorem compOffMod_compOff_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hoff : compOffMod.Placed p idx) :
    Meets w p (idx "compOff") ((compOffSpec w).withCost fun x _ => compOffCost x.1.n x.1.m) :=
  compOff_meets hw1 (get_proc hoff "compOff")
    (compOffLoop_meets hw1 (get_proc hoff "compOffLoop")
      (compOffBfs_meets hw1 (get_proc hoff "compOffBfs")
        (compOffScan_meets hw1 (get_proc hoff "compOffScan"))))

theorem inducedMod_inducedSubgraph_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hind : inducedMod.Placed p idx) :
    Meets w p (idx "inducedSubgraph")
      ((inducedSubgraphSpec w).withCost fun x _ => inducedSubgraphCost x.1.n x.1.m) :=
  inducedSubgraph_meets hw1 (get_proc hind "inducedSubgraph")

theorem simpleShadowMod_simpleShadow_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hsh : simpleShadowMod.Placed p idx) :
    Meets w p (idx "simpleShadow")
      ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m) :=
  simpleShadow_meets hw1 (get_proc hsh "simpleShadow")
    (shadowScan_meets hw1 (get_proc hsh "shadowScan"))

/-! ## Combined `wramGraphMod` entry points -/

theorem wramGraphMod_incBuild_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (harr : arrayMod.Placed p idx) (hg : wramGraphMod.Placed p idx) :
    Meets w p (idx "incBuild") ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m) :=
  incMod_incBuild_meets hw1 harr (wramGraphMod_placed_inc hg)

theorem wramGraphMod_components_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hg : wramGraphMod.Placed p idx) :
    Meets w p (idx "components") ((componentsSpec w).withCost fun x _ => componentsCost x.1.n x.1.m) :=
  compMod_components_meets hw1 (wramGraphMod_placed_comp hg)

theorem wramGraphMod_compOff_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hg : wramGraphMod.Placed p idx) :
    Meets w p (idx "compOff") ((compOffSpec w).withCost fun x _ => compOffCost x.1.n x.1.m) :=
  compOffMod_compOff_meets hw1 (wramGraphMod_placed_compOff hg)

theorem wramGraphMod_inducedSubgraph_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hg : wramGraphMod.Placed p idx) :
    Meets w p (idx "inducedSubgraph")
      ((inducedSubgraphSpec w).withCost fun x _ => inducedSubgraphCost x.1.n x.1.m) :=
  inducedMod_inducedSubgraph_meets hw1 (wramGraphMod_placed_induced hg)

theorem wramGraphMod_simpleShadow_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hg : wramGraphMod.Placed p idx) :
    Meets w p (idx "simpleShadow")
      ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m) :=
  simpleShadowMod_simpleShadow_meets hw1 (wramGraphMod_placed_simpleShadow hg)

end MinorDecomp.Wram
