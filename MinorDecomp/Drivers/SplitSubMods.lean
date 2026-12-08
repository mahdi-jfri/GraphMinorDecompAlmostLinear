module

public import MinorDecomp.Drivers.SplitHelpers
public import MinorDecomp.Drivers.SplitWallExtractAlgo
public import MinorDecomp.Torso.Lemma61Algo
public import MinorDecomp.Torso.Lemma71Algo
public import MinorDecomp.Lean.Centroid
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete `w`-independent sub-module bindings for Lemma 5.1 (`SplitSubMods`)

Wires the existing deterministic Word-RAM sub-modules (`wramGraphMod`, `flowMod`, `orderedBagsMod`,
`mapCompressMod`, `torsoBuildMod`, `lemma61ChordsMod`, `lemma61Mod`, `lemma71Mod`,
`wallExtractMod`, `splitHelpersMod`, `centroidMod`, `arrayMod`, `stackMod`) with explicit
`w`-independent natural-number cost constants for `SplitBudgetParams`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Flow

/-! ## Concrete `w`-independent cost constants -/

def splitK_inc : ℕ := 200
def splitK_comp : ℕ := 300
def splitK_flow : ℕ := 1500
def splitK_ord : ℕ := 19900
def splitK_ch : ℕ := 4200
def splitK_tb : ℕ := 2700
def splitK_mq : ℕ := 900
def splitK_mc : ℕ := 6000
def splitK_cent : ℕ := 1200
def splitK_we : ℕ := 11800
def splitK_41 : ℕ := 47000
def splitK_hc : ℕ := 1000
def splitK_51 : ℕ := 35300

/-! ## Concrete `Meets` theorems for every sub-module -/

theorem split_incBuild_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "incBuild") ((incBuildSpec w).withCost fun x _ =>
      splitK_inc * (x.1.size + 1)) := by
  have hcnt := incCount_meets (w := w) hw
    (hg.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [wramGraphMod, incMod]))
  have hpre := prefixSums_meets (w := w)
    (arrayMod_get ha (n := "prefixSums") (by first | mem_step | simp [arrayMod]))
  have hfill := incFill_meets (w := w) hw
    (hg.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [wramGraphMod, incMod]))
  have hinc := incBuild_meets hw
    (hg.get (n := "incBuild") (b := fun idx => incBuild (idx "incCount") (idx "prefixSums")
      (idx "incFill")) (by first | mem_step | simp [wramGraphMod, incMod]))
    hcnt hpre hfill
  refine hinc.withCost_mono fun x _ => ?_
  unfold incBuildCost splitK_inc Graph.size; wr_omega

theorem split_compOff_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hg : wramGraphMod.Placed p idx) :
    Meets w p (idx "compOff") ((compOffSpec w).withCost fun x _ =>
      splitK_comp * (x.1.size + 1)) := by
  have hsc := compOffScan_meets (w := w) hw
    (hg.get (n := "compOffScan") (b := fun _ => compOffScan) (by first | mem_step | simp [wramGraphMod, compOffMod]))
  have hbfs := compOffBfs_meets hw
    (hg.get (n := "compOffBfs") (b := fun idx => compOffBfs (idx "compOffScan"))
      (by first | mem_step | simp [wramGraphMod, compOffMod])) hsc
  have hlp := compOffLoop_meets hw
    (hg.get (n := "compOffLoop") (b := fun idx => compOffLoop (idx "compOffBfs"))
      (by first | mem_step | simp [wramGraphMod, compOffMod])) hbfs
  have hco := compOff_meets hw
    (hg.get (n := "compOff") (b := fun idx => compOff (idx "compOffLoop"))
      (by first | mem_step | simp [wramGraphMod, compOffMod])) hlp
  refine hco.withCost_mono fun x _ => ?_
  unfold compOffCost splitK_comp Graph.size; wr_omega

theorem split_flow_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed p idx) (hs : stackMod.Placed p idx) (hfl : flowMod.Placed p idx) :
    Meets w p (idx "disjointPaths") ((disjointPathsSpec w).withCost fun x _ =>
      splitK_flow * disjointPathsCostShape x []) := by
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hqnew := queueNew_meets (w := w) (hs.get (n := "queueNew") (b := fun _ => queueNew) (by first | mem_step | simp [stackMod]))
  have henq := enqueue_meets (w := w) (hs.get (n := "enqueue") (b := fun _ => enqueue) (by first | mem_step | simp [stackMod]))
  have hdeq := dequeue_meets (w := w) (hs.get (n := "dequeue") (b := fun _ => dequeue) (by first | mem_step | simp [stackMod]))
  have hqsz := queueSize_meets (w := w) (hs.get (n := "queueSize") (b := fun _ => queueSize) (by first | mem_step | simp [stackMod]))
  have hscan := flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (b := fun idx => flowBfsScanOut (idx "enqueue")) (by first | mem_step | simp [flowMod])) henq
  have hbfs := flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound") (b := fun idx => flowBfsRound (idx "fill") (idx "enqueue")
      (idx "dequeue") (idx "queueSize") (idx "flowBfsScanOut")) (by first | mem_step | simp [flowMod]))
    hfill henq hdeq hqsz hscan
  have hrem := flowAugRemove_meets (w := w)
    (hfl.get (n := "flowAugRemove") (b := fun _ => flowAugRemove) (by first | mem_step | simp [flowMod]))
  have hadd := flowAugAdd_meets (w := w)
    (hfl.get (n := "flowAugAdd") (b := fun _ => flowAugAdd) (by first | mem_step | simp [flowMod]))
  have hwo := flowWriteOnePath_meets (w := w)
    (hfl.get (n := "flowWriteOnePath") (b := fun _ => flowWriteOnePath) (by first | mem_step | simp [flowMod]))
  have hwP := flowWritePaths_meets (w := w)
    (hfl.get (n := "flowWritePaths") (b := fun idx => flowWritePaths (idx "flowWriteOnePath"))
      (by first | mem_step | simp [flowMod])) hwo
  have hwS := flowWriteSep_meets (w := w)
    (hfl.get (n := "flowWriteSep") (b := fun _ => flowWriteSep) (by first | mem_step | simp [flowMod]))
  have hdp := disjointPaths_meets
    (hfl.get (n := "disjointPaths") (b := fun idx => disjointPaths (idx "fill") (idx "queueNew")
      (idx "flowBfsRound") (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths")
      (idx "flowWriteSep")) (by first | mem_step | simp [flowMod]))
    hfill hqnew hbfs hrem hadd hwP hwS
  refine hdp.withCost_mono fun x _ => ?_
  exact disjointPathsCost_le x.G.n x.G.m x.k

theorem split_orderedBags_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (ho : orderedBagsMod.Placed p idx) (hfl : flowMod.Placed p idx)
    (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) (hs : stackMod.Placed p idx) :
    Meets w p (idx "orderedBagsMain") ((orderedBagsSpec w).withCost fun x _ =>
      splitK_ord * orderedBagsCostShape x.d x.F.graph.n x.F.graph.m x.F.sites.length) := by
  have hinit := ordInitRange_meets (w := w) (ho.get (n := "ordInitRange") (b := fun _ => ordInitRange) (by first | mem_step | simp [orderedBagsMod]))
  have hmark := ordMarkList_meets (w := w) (ho.get (n := "ordMarkList") (b := fun _ => ordMarkList) (by first | mem_step | simp [orderedBagsMod]))
  have hleafW := ordLeafWrite_meets (w := w) (ho.get (n := "ordLeafWrite") (b := fun _ => ordLeafWrite) (by first | mem_step | simp [orderedBagsMod]))
  have hmarkB := ordBuildMarkB_meets (w := w) (ho.get (n := "ordBuildMarkB") (b := fun _ => ordBuildMarkB) (by first | mem_step | simp [orderedBagsMod]))
  have hrenum := ordRenumber_meets (w := w) (ho.get (n := "ordRenumber") (b := fun _ => ordRenumber) (by first | mem_step | simp [orderedBagsMod]))
  have hmap := ordMapList_meets (w := w) (ho.get (n := "ordMapList") (b := fun _ => ordMapList) (by first | mem_step | simp [orderedBagsMod]))
  have hcls := ordClassifyEdge_meets (w := w) (ho.get (n := "ordClassifyEdge") (b := fun _ => ordClassifyEdge) (by first | mem_step | simp [orderedBagsMod]))
  have hcnt := ordSplitEdgesCount_meets
    (ho.get (n := "ordSplitEdgesCount") (b := fun idx => ordSplitEdgesCount (idx "ordClassifyEdge")) (by first | mem_step | simp [orderedBagsMod])) hcls
  have hwr := ordSplitEdgesWrite_meets
    (ho.get (n := "ordSplitEdgesWrite") (b := fun idx => ordSplitEdgesWrite (idx "ordClassifyEdge")) (by first | mem_step | simp [orderedBagsMod])) hcls
  have hmarkAll := ordMarkAllRet_meets
    (ho.get (n := "ordMarkAllRet") (b := fun idx => ordMarkAllRet (idx "ordMarkList")) (by first | mem_step | simp [orderedBagsMod])) hmark
  have hcoll := ordCollectMarked_meets (w := w)
    (ho.get (n := "ordCollectMarked") (b := fun _ => ordCollectMarked) (by first | mem_step | simp [orderedBagsMod]))
  have hleafS := ordLeafStep_meets
    (ho.get (n := "ordLeafStep") (b := fun idx => ordLeafStep (idx "ordMarkList") (idx "ordLeafWrite")) (by first | mem_step | simp [orderedBagsMod]))
    hmark hleafW
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hinc := split_incBuild_meets hw hg ha
  have hflow := split_flow_meets (w := w) ha hs hfl
  have hcutFl := ordRunCutFlow_meets
    (ho.get (n := "ordRunCutFlow") (b := fun idx => ordRunCutFlow (idx "incBuild") (idx "fill")
      (idx "ordMarkList") (idx "disjointPaths")) (by first | mem_step | simp [orderedBagsMod]))
    hinc hfill hmark hflow
  have hcutMk := ordRunCutMark_meets
    (ho.get (n := "ordRunCutMark") (b := fun idx => ordRunCutMark (idx "ordMarkList")
      (idx "ordBuildMarkB")) (by first | mem_step | simp [orderedBagsMod]))
    hmark hmarkB
  have hcut := ordRunCut_meets
    (ho.get (n := "ordRunCut") (b := fun idx => ordRunCut (idx "ordRunCutFlow")
      (idx "ordRunCutMark")) (by first | mem_step | simp [orderedBagsMod]))
    hcutFl hcutMk
  have hbuildRen := ordBuildRenum_meets
    (ho.get (n := "ordBuildRenum") (b := fun idx => ordBuildRenum (idx "ordRenumber")) (by first | mem_step | simp [orderedBagsMod]))
    hrenum
  have hbuildGr := ordBuildGraphs_meets
    (ho.get (n := "ordBuildGraphs") (b := fun idx => ordBuildGraphs (idx "ordBuildRenum")
      (idx "ordSplitEdgesCount") (idx "ordSplitEdgesWrite")) (by first | mem_step | simp [orderedBagsMod]))
    hbuildRen hcnt hwr
  have hbuildSide := ordBuildMapsSide_meets
    (ho.get (n := "ordBuildMapsSide") (b := fun idx => ordBuildMapsSide (idx "ordMapList")) (by first | mem_step | simp [orderedBagsMod]))
    hmap
  have hbuildMp := ordBuildMaps_meets
    (ho.get (n := "ordBuildMaps") (b := fun idx => ordBuildMaps (idx "ordBuildMapsSide")) (by first | mem_step | simp [orderedBagsMod]))
    hbuildSide
  have hbuild := ordBuildChildren_meets
    (ho.get (n := "ordBuildChildren") (b := fun idx => ordBuildChildren (idx "ordBuildGraphs")
      (idx "ordBuildMaps")) (by first | mem_step | simp [orderedBagsMod]))
    hbuildGr hbuildMp
  have hsplit := ordSplitStep_meets
    (ho.get (n := "ordSplitStep") (b := fun idx => ordSplitStep (idx "ordRunCut") (idx "ordBuildChildren")) (by first | mem_step | simp [orderedBagsMod]))
    hcut hbuild
  have hrec := ordRec_meets
    (ho.get (n := "ordRec") (b := fun idx => ordRec (idx "ordLeafStep") (idx "ordSplitStep") (idx "ordRec")) (by first | mem_step | simp [orderedBagsMod]))
    hleafS hsplit
  have hmain := orderedBagsMain_meets
    (ho.get (n := "orderedBagsMain") (b := fun idx => orderedBagsMain (idx "ordInitRange")
      (idx "ordRec") (idx "ordMarkAllRet") (idx "ordCollectMarked")) (by first | mem_step | simp [orderedBagsMod]))
    hinit hrec hmarkAll hcoll
  refine hmain.withCost_mono_on (P := fun x _ => 1 ≤ x.F.sites.length) (fun x args g c hx => ?_)
    (fun x _ hx => ?_)
  · simp only [orderedBagsSpec, Assn.iSup_apply] at hx
    rcases hx with ⟨g0, ys0, h0, h⟩
    obtain ⟨⟨_, _, hne, _, _, _, _, _⟩, _⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using h)
    exact Assn.pure_mul_apply.mpr ⟨List.length_pos_iff.mpr hne, trivial⟩
  · exact orderedBags_time_dom (C₁ := splitK_inc + splitK_flow + 350 + 300 + 1050 + 500) (C₂ := 200) hx

theorem split_lemma61Chords_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hm : lemma61ChordsMod.Placed p idx) (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "ordCellsBuildMap") ((ordCellsBuildMapSpec w).withCost fun s _ =>
      splitK_ch * (s.n + s.R.map.F + s.R.cells.length + 1)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hinc := split_incBuild_meets hw hg ha
  have hshad := simpleShadow_meets (w := w) hw
    (hg.get (n := "simpleShadow") (b := fun idx => simpleShadow (idx "shadowScan"))
      (by first | mem_step | simp [wramGraphMod, simpleShadowMod]))
    (shadowScan_meets (w := w) hw (hg.get (n := "shadowScan") (b := fun _ => shadowScan)
      (by first | mem_step | simp [wramGraphMod, simpleShadowMod])))
  have hadd := mapAddEdge_meets (w := w) (hm.get (n := "mapAddEdge") (b := fun _ => mapAddEdge) (by first | mem_step | simp [lemma61ChordsMod]))
  have hfind := ordFindPorts_meets (w := w) (hm.get (n := "ordFindPorts") (b := fun _ => ordFindPorts) (by first | mem_step | simp [lemma61ChordsMod]))
  have hone := ordCellDrawOne_meets (hm.get (n := "ordCellDrawOne")
    (b := fun idx => ordCellDrawOne (idx "ordFindPorts") (idx "mapAddEdge")) (by first | mem_step | simp [lemma61ChordsMod])) hfind hadd
  have hloop := ordCellsDrawLoop_meets (hm.get (n := "ordCellsDrawLoop")
    (b := fun idx => ordCellsDrawLoop (idx "ordCellDrawOne")) (by first | mem_step | simp [lemma61ChordsMod])) hone
  have hload := mapLoadNode_meets (hm.get (n := "mapLoadNode")
    (b := fun idx => mapLoadNode (idx "copy") (idx "fill")) (by first | mem_step | simp [lemma61ChordsMod])) hcopy hfill
  have hmark := mapMarkRealList_meets (w := w) (hm.get (n := "mapMarkRealList")
    (b := fun _ => mapMarkRealList) (by first | mem_step | simp [lemma61ChordsMod]))
  have hpack := mapPackBase_meets (hm.get (n := "mapPackBase")
    (b := fun idx => mapPackBase (idx "copy")) (by first | mem_step | simp [lemma61ChordsMod])) hcopy
  have hbuild := ordCellsBuildMap_meets (hm.get (n := "ordCellsBuildMap")
    (b := fun idx => ordCellsBuildMap (idx "mapLoadNode") (idx "ordCellsDrawLoop")
      (idx "incBuild") (idx "simpleShadow") (idx "mapMarkRealList") (idx "mapPackBase"))
    (by first | mem_step | simp [lemma61ChordsMod])) hload hloop hinc hshad hmark hpack
  refine hbuild.withCost_mono fun s _ => ?_
  unfold splitK_inc splitK_ch; wr_omega

theorem split_lemma61_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hl61 : lemma61Mod.Placed p idx) (hch : lemma61ChordsMod.Placed p idx)
    (ho : orderedBagsMod.Placed p idx) (hfl : flowMod.Placed p idx)
    (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) (hs : stackMod.Placed p idx) :
    Meets w p (idx "lemma61Main") ((lemma61Spec w).withCost fun s _ =>
      splitK_41 * lemma61CostShape s) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hmap := ordMapList_meets (w := w)
    (ho.get (n := "ordMapList") (b := fun _ => ordMapList) (by first | mem_step | simp [orderedBagsMod]))
  have hmark := ordMarkList_meets (w := w)
    (ho.get (n := "ordMarkList") (b := fun _ => ordMarkList) (by first | mem_step | simp [orderedBagsMod]))
  have hKch := split_lemma61Chords_meets hw hch hg ha
  have hKord := split_orderedBags_meets hw ho hfl hg ha hs
  have hded := vortDedupVerts_meets (w := w) (hl61.get (n := "vortDedupVerts") (b := fun _ => vortDedupVerts) (by first | mem_step | simp [lemma61Mod]))
  have hme := vortMapEdges_meets (w := w) (hl61.get (n := "vortMapEdges") (b := fun _ => vortMapEdges) (by first | mem_step | simp [lemma61Mod]))
  have hclr := vortClearVmap_meets (w := w) (hl61.get (n := "vortClearVmap") (b := fun _ => vortClearVmap) (by first | mem_step | simp [lemma61Mod]))
  have hbl := vortBuildLoc_meets
    (hl61.get (n := "vortBuildLoc") (b := fun idx => vortBuildLoc (idx "vortDedupVerts")
      (idx "vortMapEdges") (idx "ordMapList") (idx "vortClearVmap")) (by first | mem_step | simp [lemma61Mod]))
    hded hme hmap hclr
  have hcf := vortEmitCliqueFrom_meets (w := w) (hl61.get (n := "vortEmitCliqueFrom") (b := fun _ => vortEmitCliqueFrom) (by first | mem_step | simp [lemma61Mod]))
  have hcb := vortEmitCliqueBag_meets
    (hl61.get (n := "vortEmitCliqueBag") (b := fun idx => vortEmitCliqueBag (idx "vortEmitCliqueFrom")) (by first | mem_step | simp [lemma61Mod])) hcf
  have hel := vortEmitEdgesLoop_meets
    (hl61.get (n := "vortEmitEdgesLoop") (b := fun idx => vortEmitEdgesLoop (idx "vortEmitCliqueBag")) (by first | mem_step | simp [lemma61Mod])) hcb
  have hbg := vortEmitBagsLoop_meets
    (hl61.get (n := "vortEmitBagsLoop") (b := fun idx => vortEmitBagsLoop (idx "ordMapList")) (by first | mem_step | simp [lemma61Mod])) hmap
  have heo := vortEmitOne_meets
    (hl61.get (n := "vortEmitOne") (b := fun idx => vortEmitOne (idx "copy") (idx "ordMapList")
      (idx "ordMarkList") (idx "vortEmitEdgesLoop") (idx "vortEmitBagsLoop")) (by first | mem_step | simp [lemma61Mod]))
    hcopy hmap hmark hel hbg
  have hp1 := vortProcessOne_meets
    (hl61.get (n := "vortProcessOne") (b := fun idx => vortProcessOne (idx "vortBuildLoc")
      (idx "orderedBagsMain") (idx "vortEmitOne")) (by first | mem_step | simp [lemma61Mod])) hbl hKord heo
  have hvl := lemma61VortLoop_meets
    (hl61.get (n := "lemma61VortLoop") (b := fun idx => lemma61VortLoop (idx "vortProcessOne")) (by first | mem_step | simp [lemma61Mod])) hp1
  have hnd := lemma61MarkNodes_meets (w := w) (hl61.get (n := "lemma61MarkNodes") (b := fun _ => lemma61MarkNodes) (by first | mem_step | simp [lemma61Mod]))
  have hmain := lemma61Main_meets
    (hl61.get (n := "lemma61Main") (b := fun idx => lemma61Main (idx "fill") (idx "ordCellsBuildMap")
      (idx "lemma61VortLoop") (idx "ordMarkList") (idx "lemma61MarkNodes")) (by first | mem_step | simp [lemma61Mod]))
    hfill hKch hvl hmark hnd
  exact hmain.withCost_mono fun s _ => Nat.mul_le_mul_right _ (by decide)

theorem split_torsoBuild_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (htb : torsoBuildMod.Placed p idx) (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "buildTorsoEdges") ((buildTorsoEdgesSpec w).withCost fun s _ =>
      splitK_tb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)) ∧
    Meets w p (idx "markQueryEdgesInF") ((markQueryEdgesInFSpec w).withCost fun s _ =>
      splitK_mq * (s.F_graph.n + s.F_graph.m + s.Gq.m + 1)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hinc := split_incBuild_meets hw hg ha
  have hcomp := split_compOff_meets hw hg
  have hshad := simpleShadow_meets hw
    (hg.get (n := "simpleShadow") (b := fun idx => simpleShadow (idx "shadowScan"))
      (by first | mem_step | simp [wramGraphMod, simpleShadowMod]))
    (shadowScan_meets hw (hg.get (n := "shadowScan") (b := fun _ => shadowScan)
      (by first | mem_step | simp [wramGraphMod, simpleShadowMod])))
  have hfrom := tbEmitPairsFrom_meets (w := w) (htb.get (n := "tbEmitPairsFrom") (b := fun _ => tbEmitPairsFrom) (by first | mem_step | simp [torsoBuildMod]))
  have hrange := tbEmitRange_meets (htb.get (n := "tbEmitRange") (b := fun idx => tbEmitRange (idx "tbEmitPairsFrom")) (by first | mem_step | simp [torsoBuildMod])) hfrom
  have hind := tbEmitInduced_meets (w := w) (htb.get (n := "tbEmitInduced") (b := fun _ => tbEmitInduced) (by first | mem_step | simp [torsoBuildMod]))
  have hcc := tbEmitCompCliques_meets (htb.get (n := "tbEmitCompCliques") (b := fun idx => tbEmitCompCliques (idx "tbEmitRange")) (by first | mem_step | simp [torsoBuildMod])) hrange
  have hemit := tbEmitCand_meets (htb.get (n := "tbEmitCand") (b := fun idx => tbEmitCand (idx "tbEmitInduced")
    (idx "tbEmitCompCliques") (idx "tbEmitRange")) (by first | mem_step | simp [torsoBuildMod])) hind hcc hrange
  have hcand := tbBuildCand_meets (htb.get (n := "tbBuildCand") (b := fun idx => tbBuildCand (idx "incBuild")
    (idx "compOff") (idx "tbEmitCand")) (by first | mem_step | simp [torsoBuildMod])) hinc hcomp hemit
  have hsc := tbShadowAndCopy_meets (htb.get (n := "tbShadowAndCopy") (b := fun idx => tbShadowAndCopy (idx "incBuild")
    (idx "simpleShadow") (idx "copy")) (by first | mem_step | simp [torsoBuildMod])) hinc hshad hcopy
  have hbuild := buildTorsoEdges_meets (htb.get (n := "buildTorsoEdges") (b := fun idx => buildTorsoEdges
    (idx "tbBuildCand") (idx "tbShadowAndCopy")) (by first | mem_step | simp [torsoBuildMod])) hcand hsc
  have hstamp := mqStampF_meets (w := w) (htb.get (n := "mqStampF") (b := fun _ => mqStampF) (by first | mem_step | simp [torsoBuildMod]))
  have hscan := mqScanQ_meets (w := w) (htb.get (n := "mqScanQ") (b := fun _ => mqScanQ) (by first | mem_step | simp [torsoBuildMod]))
  have hmq := markQueryEdgesInF_meets (htb.get (n := "markQueryEdgesInF") (b := fun idx => markQueryEdgesInF
    (idx "incBuild") (idx "fill") (idx "mqStampF") (idx "mqScanQ")) (by first | mem_step | simp [torsoBuildMod])) hinc hfill hstamp hscan
  exact ⟨hbuild.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (by decide),
    hmq.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (by decide)⟩

theorem split_mapCompress_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : mapCompressMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "mapCompress") ((mapCompressSpec w).withCost fun s _ =>
      splitK_mc * (s.M.F + s.b + 1)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hskip := mapSkipDead_meets (w := w) (hm.get (n := "mapSkipDead") (b := fun _ => mapSkipDead) (by first | mem_step | simp [mapCompressMod]))
  have heval := mapSpliceEval_meets (hm.get (n := "mapSpliceEval") (b := fun idx => mapSpliceEval (idx "mapSkipDead")) (by first | mem_step | simp [mapCompressMod])) hskip
  have hwrite := mapSpliceWrite_meets (w := w) (hm.get (n := "mapSpliceWrite") (b := fun _ => mapSpliceWrite) (by first | mem_step | simp [mapCompressMod]))
  have hsplice := mapSpliceEdge_meets (hm.get (n := "mapSpliceEdge") (b := fun idx => mapSpliceEdge (idx "mapSpliceEval") (idx "mapSpliceWrite")) (by first | mem_step | simp [mapCompressMod])) heval hwrite
  have hvis := mapFloodVisit_meets (w := w) (hm.get (n := "mapFloodVisit") (b := fun _ => mapFloodVisit) (by first | mem_step | simp [mapCompressMod]))
  have hflood := mapFloodOrbit_meets (hm.get (n := "mapFloodOrbit") (b := fun idx => mapFloodOrbit (idx "mapFloodVisit")) (by first | mem_step | simp [mapCompressMod])) hvis
  have hfillS := mapFillSlice_meets (w := w) (hm.get (n := "mapFillSlice") (b := fun _ => mapFillSlice) (by first | mem_step | simp [mapCompressMod]))
  have hidx := mapBuildNewIdx_meets (w := w) (hm.get (n := "mapBuildNewIdx") (b := fun _ => mapBuildNewIdx) (by first | mem_step | simp [mapCompressMod]))
  have hcarr := mapCompactArr_meets (w := w) (hm.get (n := "mapCompactArr") (b := fun _ => mapCompactArr) (by first | mem_step | simp [mapCompressMod]))
  have hcomp := mapCompact_meets (hm.get (n := "mapCompact") (b := fun idx => mapCompact (idx "mapBuildNewIdx") (idx "mapCompactArr")) (by first | mem_step | simp [mapCompressMod])) hidx hcarr
  have hlab := mapLabelOrbits_meets (hm.get (n := "mapLabelOrbits") (b := fun idx => mapLabelOrbits (idx "mapFloodOrbit") (idx "fill")) (by first | mem_step | simp [mapCompressMod])) hflood hfill
  have hsp := mapSeedPred_meets (hm.get (n := "mapSeedPred") (b := fun idx => mapSeedPred (idx "mapFloodOrbit")) (by first | mem_step | simp [mapCompressMod])) hflood
  have hsv := mapSeedVortices_meets (hm.get (n := "mapSeedVortices") (b := fun idx => mapSeedVortices (idx "mapFloodOrbit")) (by first | mem_step | simp [mapCompressMod])) hflood
  have hbfs := mapBfsForest_meets (hm.get (n := "mapBfsForest") (b := fun idx => mapBfsForest (idx "mapFloodOrbit")) (by first | mem_step | simp [mapCompressMod])) hflood
  have hastep := mapApplyStep_meets (hm.get (n := "mapApplyStep") (b := fun idx => mapApplyStep (idx "mapSpliceEdge") (idx "mapFillSlice")) (by first | mem_step | simp [mapCompressMod])) hsplice hfillS
  have haf := mapApplyForest_meets (hm.get (n := "mapApplyForest") (b := fun idx => mapApplyForest (idx "mapApplyStep")) (by first | mem_step | simp [mapCompressMod])) hastep
  have hrem := mapRemapFaces_meets (w := w) (hm.get (n := "mapRemapFaces") (b := fun _ => mapRemapFaces) (by first | mem_step | simp [mapCompressMod]))
  have hload := mapLoadEnc_meets (hm.get (n := "mapLoadEnc") (b := fun idx => mapLoadEnc (idx "copy")) (by first | mem_step | simp [mapCompressMod])) hcopy
  have hp1s := mapPass1Setup_meets (hm.get (n := "mapPass1Setup") (b := fun idx => mapPass1Setup (idx "mapLoadEnc") (idx "fill")
    (idx "mapLabelOrbits") (idx "mapSeedPred") (idx "mapFloodOrbit") (idx "mapBfsForest")) (by first | mem_step | simp [mapCompressMod])) hload hfill hlab hsp hflood hbfs
  have hp1f := mapPass1Finish_meets (hm.get (n := "mapPass1Finish") (b := fun idx => mapPass1Finish (idx "mapApplyForest") (idx "mapCompact")
    (idx "mapRemapFaces")) (by first | mem_step | simp [mapCompressMod])) haf hcomp hrem
  have hp1 := mapPass1_meets (hm.get (n := "mapPass1") (b := fun idx => mapPass1 (idx "mapPass1Setup") (idx "mapPass1Finish")) (by first | mem_step | simp [mapCompressMod])) hp1s hp1f
  have hp2s := mapPass2Setup_meets (hm.get (n := "mapPass2Setup") (b := fun idx => mapPass2Setup (idx "mapLoadEnc") (idx "fill")
    (idx "mapLabelOrbits") (idx "mapSeedVortices") (idx "mapSeedPred") (idx "mapFloodOrbit") (idx "mapBfsForest")) (by first | mem_step | simp [mapCompressMod])) hload hfill hlab hsv hsp hflood hbfs
  have hp2f := mapPass2Finish_meets (hm.get (n := "mapPass2Finish") (b := fun idx => mapPass2Finish (idx "mapApplyForest") (idx "mapCompact")
    (idx "mapRemapFaces")) (by first | mem_step | simp [mapCompressMod])) haf hcomp hrem
  have hp2 := mapPass2_meets (hm.get (n := "mapPass2") (b := fun idx => mapPass2 (idx "mapPass2Setup") (idx "mapPass2Finish")) (by first | mem_step | simp [mapCompressMod])) hp2s hp2f
  have hmc := mapCompress_meets (hm.get (n := "mapCompress") (b := fun idx => mapCompress (idx "mapPass1") (idx "mapPass2")) (by first | mem_step | simp [mapCompressMod])) hp1 hp2
  refine hmc.withCost_mono fun s _ => ?_
  unfold splitK_mc; wr_omega

theorem split_lemma71_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hl : lemma71Mod.Placed p idx) (htb : torsoBuildMod.Placed p idx)
    (hmc : mapCompressMod.Placed p idx) (ho : orderedBagsMod.Placed p idx)
    (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "lemma71Main") ((lemma71Spec w).withCost fun s _ =>
      splitK_51 * lemma71CostShape s) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hmark := ordMarkList_meets (w := w) (ho.get (n := "ordMarkList") (b := fun _ => ordMarkList) (by first | mem_step | simp [orderedBagsMod]))
  have hinc := split_incBuild_meets hw hg ha
  have hshad := simpleShadow_meets hw
    (hg.get (n := "simpleShadow") (b := fun idx => simpleShadow (idx "shadowScan")) (by first | mem_step | simp [wramGraphMod, simpleShadowMod]))
    (shadowScan_meets hw (hg.get (n := "shadowScan") (b := fun _ => shadowScan) (by first | mem_step | simp [wramGraphMod, simpleShadowMod])))
  have ⟨htb_m, hmq_m⟩ := split_torsoBuild_meets hw htb hg ha
  have hmc_m := split_mapCompress_meets (w := w) hmc ha
  have happ := l71AppendUnseen_meets (w := w) (hl.get (n := "l71AppendUnseen") (b := fun _ => l71AppendUnseen) (by first | mem_step | simp [lemma71Mod]))
  have hcnt := l71CountSurv_meets (w := w) (hl.get (n := "l71CountSurv") (b := fun _ => l71CountSurv) (by first | mem_step | simp [lemma71Mod]))
  have hskip := l71SkipVortex_meets (w := w) (hl.get (n := "l71SkipVortex") (b := fun _ => l71SkipVortex) (by first | mem_step | simp [lemma71Mod]))
  have hscan := l71ScanVortices_meets
    (hl.get (n := "l71ScanVortices") (b := fun idx => l71ScanVortices (idx "l71SkipVortex") (idx "l71CountSurv")
      (idx "l71AppendUnseen")) (by first | mem_step | simp [lemma71Mod])) hskip hcnt happ
  have hbq := l71BuildBaseQuery_meets (w := w) (hl.get (n := "l71BuildBaseQuery") (b := fun _ => l71BuildBaseQuery) (by first | mem_step | simp [lemma71Mod]))
  have hrm := l71BuildRestMap_meets (hl.get (n := "l71BuildRestMap") (b := fun idx => l71BuildRestMap (idx "copy")) (by first | mem_step | simp [lemma71Mod])) hcopy
  have hcoll1 := l71CollectOneVortEdges_meets (w := w) (hl.get (n := "l71CollectOneVortEdges") (b := fun _ => l71CollectOneVortEdges) (by first | mem_step | simp [lemma71Mod]))
  have hcoll := l71CollectVortEdges_meets (hl.get (n := "l71CollectVortEdges") (b := fun idx => l71CollectVortEdges (idx "l71SkipVortex")
    (idx "l71CollectOneVortEdges")) (by first | mem_step | simp [lemma71Mod])) hskip hcoll1
  have hcms := l71CopyMarkedSlice_meets (w := w) (hl.get (n := "l71CopyMarkedSlice") (b := fun _ => l71CopyMarkedSlice) (by first | mem_step | simp [lemma71Mod]))
  have hcm := l71CopyMarkedEdges_meets (hl.get (n := "l71CopyMarkedEdges") (b := fun idx => l71CopyMarkedEdges (idx "l71CopyMarkedSlice")) (by first | mem_step | simp [lemma71Mod])) hcms
  have hes := l71EmitSites_meets (w := w) (hl.get (n := "l71EmitSites") (b := fun _ => l71EmitSites) (by first | mem_step | simp [lemma71Mod]))
  have hed := l71EmitDedupVerts_meets (w := w) (hl.get (n := "l71EmitDedupVerts") (b := fun _ => l71EmitDedupVerts) (by first | mem_step | simp [lemma71Mod]))
  have hek := l71EmitKeptEdges_meets (w := w) (hl.get (n := "l71EmitKeptEdges") (b := fun _ => l71EmitKeptEdges) (by first | mem_step | simp [lemma71Mod]))
  have heo := l71EmitOneOldBag_meets (w := w) (hl.get (n := "l71EmitOneOldBag") (b := fun _ => l71EmitOneOldBag) (by first | mem_step | simp [lemma71Mod]))
  have hemr := l71EmitMergedBagRange_meets (hl.get (n := "l71EmitMergedBagRange") (b := fun idx => l71EmitMergedBagRange (idx "l71EmitOneOldBag")) (by first | mem_step | simp [lemma71Mod])) heo
  have hemb := l71EmitMergedBags_meets (hl.get (n := "l71EmitMergedBags") (b := fun idx => l71EmitMergedBags (idx "l71EmitMergedBagRange")) (by first | mem_step | simp [lemma71Mod])) hemr
  have hev := l71EmitOneVortex_meets (hl.get (n := "l71EmitOneVortex") (b := fun idx => l71EmitOneVortex (idx "l71SkipVortex")
    (idx "l71EmitSites") (idx "l71EmitDedupVerts") (idx "l71EmitKeptEdges") (idx "l71EmitMergedBags")) (by first | mem_step | simp [lemma71Mod]))
    hskip hes hed hek hemb
  have hea := l71EmitAllVortices_meets (hl.get (n := "l71EmitAllVortices") (b := fun idx => l71EmitAllVortices (idx "l71EmitOneVortex")) (by first | mem_step | simp [lemma71Mod])) hev
  have hs1 := l71Stage1Apex_meets (hl.get (n := "l71Stage1Apex") (b := fun idx => l71Stage1Apex (idx "copy") (idx "fill")
    (idx "ordMarkList") (idx "buildTorsoEdges") (idx "l71AppendUnseen") (idx "l71ScanVortices")) (by first | mem_step | simp [lemma71Mod]))
    hcopy hfill hmark htb_m happ hscan
  have hs2 := l71Stage2Map_meets (hl.get (n := "l71Stage2Map") (b := fun idx => l71Stage2Map (idx "l71BuildBaseQuery")
    (idx "markQueryEdgesInF") (idx "l71BuildRestMap") (idx "mapCompress")) (by first | mem_step | simp [lemma71Mod]))
    hbq hmq_m hrm hmc_m
  have hs3 := l71Stage3Vortices_meets (hl.get (n := "l71Stage3Vortices") (b := fun idx => l71Stage3Vortices (idx "l71CollectVortEdges")
    (idx "markQueryEdgesInF") (idx "l71CopyMarkedEdges") (idx "incBuild") (idx "simpleShadow") (idx "fill")
    (idx "ordMarkList") (idx "l71EmitAllVortices")) (by first | mem_step | simp [lemma71Mod]))
    hcoll hmq_m hcm hinc hshad hfill hmark hea
  have hmain := lemma71Main_meets (hl.get (n := "lemma71Main") (b := fun idx => lemma71Main (idx "l71Stage1Apex")
    (idx "l71Stage2Map") (idx "l71Stage3Vortices") (idx "copy")) (by first | mem_step | simp [lemma71Mod])) hs1 hs2 hs3 hcopy
  exact hmain.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (by decide)

theorem split_wallExtract_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hwe : wallExtractMod.Placed p idx) (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "extractWall") ((extractWallSpec w).withCost fun s _ =>
      splitK_we * (s.J.n + s.Q * s.Q + 1)) := by
  have h1 := wallExtractMod_meets hwe ha (split_incBuild_meets hw hg ha)
  refine h1.withCost_mono fun s _ => ?_
  unfold splitK_inc splitK_we; wr_omega

theorem split_findHeavyComp_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hsh : splitHelpersMod.Placed p idx) (hg : wramGraphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "splitFindHeavyComp") ((splitFindHeavyCompSpec w).withCost fun s _ =>
      splitK_hc * (s.J.size + s.X.length + 1)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get ha (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hacc := splitAccumWeights_meets (w := w)
    (hsh.get (n := "splitAccumWeights") (b := fun _ => splitAccumWeights) (by first | mem_step | simp [splitHelpersMod]))
  have hfind := splitFindHeavyId_meets (w := w)
    (hsh.get (n := "splitFindHeavyId") (b := fun _ => splitFindHeavyId) (by first | mem_step | simp [splitHelpersMod]))
  have hcoll := splitCollectKD_meets
    (hsh.get (n := "splitCollectKD") (b := fun idx => splitCollectKD (idx "copy")) (by first | mem_step | simp [splitHelpersMod])) hcopy
  have hmain := splitFindHeavyComp_meets
    (hsh.get (n := "splitFindHeavyComp") (b := fun idx => splitFindHeavyComp (idx "incBuild")
      (idx "compOff") (idx "fill") (idx "splitAccumWeights") (idx "splitFindHeavyId")
      (idx "splitCollectKD")) (by first | mem_step | simp [splitHelpersMod]))
    (split_incBuild_meets hw hg ha) (split_compOff_meets hw hg) hfill hacc hfind hcoll
  exact hmain.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (by decide)

/-! ## Shared base modules list and `NoRand` -/

/-- The 13 shared deterministic sub-modules required by `Split`. -/
def splitBaseModList : List (Module String) :=
  [splitHelpersMod, wallExtractMod, lemma71Mod, lemma61Mod, lemma61ChordsMod,
   torsoBuildMod, mapCompressMod, orderedBagsMod, centroidMod, flowMod,
   wramGraphMod, arrayMod, stackMod]

theorem splitBaseModList_noRand : ∀ m ∈ splitBaseModList, m.NoRand := by
  intro m hm
  simp only [splitBaseModList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact splitHelpersMod_noRand
  · exact wallExtractMod_noRand
  · exact lemma71Mod_noRand
  · exact lemma61Mod_noRand
  · exact lemma61ChordsMod_noRand
  · exact torsoBuildMod_noRand
  · exact mapCompressMod_noRand
  · exact orderedBagsMod_noRand
  · unfold centroidMod; wram_no_rand
  · exact flowMod_noRand
  · exact wramGraphMod_noRand
  · unfold arrayMod; wram_no_rand
  · unfold stackMod; wram_no_rand

end MinorDecomp
