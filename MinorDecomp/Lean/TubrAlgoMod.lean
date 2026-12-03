module

public import MinorDecomp.Lean.TubrAlgoMain
public import WordRAM.Module
public import WordRAM.Std.Array

import WordRAM.Sep.Tactic
import all MinorDecomp.Lean.SmallAdhesionBfs
import MinorDecomp.Lean.SBDSplitMoveLoop
import MinorDecomp.Lean.SBDReplaceRewireLeaf
import MinorDecomp.Lean.SBDReplaceRewire
import MinorDecomp.Lean.SBDReplaceBfs
import MinorDecomp.Lean.SBDReplaceWrap
import all MinorDecomp.Lean.LocalChipLists
import all MinorDecomp.Lean.LocalChipNext
import all MinorDecomp.Lean.LocalChipInc
import all MinorDecomp.Lean.LocalChipAppend
import all MinorDecomp.Lean.LocalChipRound
import all MinorDecomp.Lean.LocalChipRounds
import all MinorDecomp.Lean.LocalChipViol
import all MinorDecomp.Lean.LocalChipPick
import all MinorDecomp.Lean.LocalChipLeaf
import all MinorDecomp.Lean.LocalChipSecond
import all MinorDecomp.Lean.LocalChipTail
import all MinorDecomp.Lean.LocalChipRec
import all MinorDecomp.Lean.LocalChip

/-!
# Self-contained Word-RAM module for Korhonen's Main Lemma 4.7

`tubrMod` bundles `tubrMain` (Korhonen, Main Lemma 4.7, `the:highlevel:tunbrtounbr`)
together with all of its helper procedures:
- hypergraph store primitives (`HGraphStore`, `HGraphDelBd`, `HGraphOpsBase`, `HGraphOpsComplHelpers`),
- dynamic superbranch decomposition primitives (`SBDStore`, `SBDContractHelpers`, `SBDSplit*`,
  `SBDReplace*`, `SmallAdhesionBfs`),
- local chip enumeration (`LocalChip*`, Korhonen Lemma 7.3),
- Korhonen Lemmas 13.10 (`tubrMult`), 13.7 (`tubrSmall`), and 13.11 (`tubrBig`), and
- the three outer sweep phases (`tubrPhaseMult`, `tubrPhaseSmall`, `tubrPhaseBig`).

The only external module dependency is `WordRAM.Std.arrayMod` (for `copy`, used by `lcViol`).

Main results in this file:
- `tubrMod_noRand`: the entire module is deterministic (`NoRand`).
- `tubrMod_meets`: exact deterministic running time `tubrMainCost |E(G)| k r`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

/-! ## The self-contained Word-RAM module `tubrMod` -/

/-- External unexposed helpers (`saBfs` from `SmallAdhesionBfs.lean` and
`lcPow .. lcChip` from `LocalChip*.lean`). -/
def tubrExtMod : WordRAM.Module String :=
  ⟨[("saBfs", fun _ => saBfs),
    ("lcPow", fun _ => lcPow),
    ("lcFindNotIn", fun _ => lcFindNotIn),
    ("lcEmit", fun _ => lcEmit),
    ("lcNext", fun _ => lcNext),
    ("lcMarkList", fun _ => lcMarkList),
    ("lcDeg", fun _ => lcDeg),
    ("lcIncPrefix", fun _ => lcIncPrefix),
    ("lcAppendInc", fun idx => lcAppendInc (idx "lcMarkList")),
    ("lcCount", fun idx => lcCount (idx "lcNext")),
    ("lcArgMax", fun _ => lcArgMax),
    ("lcFilter", fun idx => lcFilter (idx "lcNext")),
    ("lcRounds", fun idx => lcRounds (idx "lcCount") (idx "lcArgMax") (idx "lcFilter")),
    ("lcViol", fun idx =>
      lcViol (idx "hgComputeBd") (idx "hgMarkCompact") (idx "hgClearMarks")
        (idx "copy") (idx "lcRounds")),
    ("lcPick", fun idx => lcPick (idx "lcFindNotIn") (idx "lcEmit")),
    ("lcLeaf", fun idx => lcLeaf (idx "hgComputeBd") (idx "lcViol") (idx "lcPick")),
    ("lcSecond", fun idx =>
      lcSecond (idx "lcDeg") (idx "lcIncPrefix") (idx "lcViol") (idx "lcAppendInc")),
    ("lcTail", fun idx => lcTail (idx "lcSecond") (idx "lcRec")),
    ("lcRec", fun idx => lcRec (idx "lcLeaf") (idx "lcTail") (idx "lcRec")),
    ("lcChip", fun idx => lcChip (idx "lcPow") (idx "lcRec"))]⟩

/-- All exposed procedures of **Korhonen, Main Lemma 4.7** (`tubrMain`, all `tubr*` procedures,
and the dynamic hypergraph / SBD store primitives), depending only on `WordRAM.Std.arrayMod`
and `tubrExtMod`. -/
def tubrMod : WordRAM.Module String :=
  ⟨[ -- Hypergraph store primitives
    ("hgInit", fun _ => hgInit),
    ("hgAddEdge", fun _ => hgAddEdge),
    ("hgAddInc", fun _ => hgAddInc),
    ("hgUnlinkSlot", fun _ => hgUnlinkSlot),
    ("hgDelEdge", fun idx => hgDelEdge (idx "hgUnlinkSlot")),
    ("hgMarkEdge", fun _ => hgMarkEdge),
    ("hgCollectBd", fun _ => hgCollectBd),
    ("hgComputeBd", fun idx => hgComputeBd (idx "hgMarkEdge") (idx "hgCollectBd")),
    ("hgAddIncList", fun idx => hgAddIncList (idx "hgAddInc")),
    ("hgMarkCompact", fun _ => hgMarkCompact),
    ("hgClearMarks", fun _ => hgClearMarks),
    -- Dynamic SBD primitives
    ("sbdInit", fun idx => sbdInit (idx "hgInit")),
    ("sbdUnlinkHalf", fun _ => sbdUnlinkHalf),
    ("sbdLinkHalf", fun _ => sbdLinkHalf),
    ("sbdAddAdhList", fun _ => sbdAddAdhList),
    ("sbdClearGlobMarks", fun _ => sbdClearGlobMarks),
    ("sbdCopyEdgeGlob", fun idx => sbdCopyEdgeGlob (idx "hgAddInc")),
    ("sbdMapGlobList", fun _ => sbdMapGlobList),
    ("sbdCheckParMoved", fun _ => sbdCheckParMoved),
    ("sbdSplitSetupArena", fun idx =>
      sbdSplitSetupArena (idx "hgAddEdge") (idx "hgAddIncList") (idx "sbdCopyEdgeGlob")),
    ("sbdSplitSetup", fun idx =>
      sbdSplitSetup (idx "hgComputeBd") (idx "sbdMapGlobList") (idx "sbdAddAdhList")
        (idx "sbdLinkHalf") (idx "sbdSplitSetupArena")),
    ("sbdSplitMoveLoop", fun idx =>
      sbdSplitMoveLoop (idx "sbdCheckParMoved") (idx "hgAddEdge") (idx "sbdCopyEdgeGlob")
        (idx "sbdUnlinkHalf") (idx "sbdLinkHalf") (idx "hgDelEdge")),
    ("sbdSplitFinalize", fun _ => sbdSplitFinalize),
    ("sbdSplit", fun idx =>
      sbdSplit (idx "sbdSplitSetup") (idx "sbdSplitMoveLoop")
        (idx "sbdClearGlobMarks") (idx "sbdSplitFinalize")),
    ("sbdSplitFamily", fun idx => sbdSplitFamily (idx "sbdSplit")),
    ("sbdCopyVertsOffset", fun _ => sbdCopyVertsOffset),
    ("sbdCopyEdgeShifted", fun idx => sbdCopyEdgeShifted (idx "hgAddEdge") (idx "hgAddInc")),
    ("sbdCopyAdhMapped", fun _ => sbdCopyAdhMapped),
    ("sbdCopyIntNodes", fun _ => sbdCopyIntNodes),
    ("sbdCopyOneIntEdgeMeta", fun idx =>
      sbdCopyOneIntEdgeMeta (idx "sbdCopyAdhMapped") (idx "sbdLinkHalf")),
    ("sbdCopyOneIntEdgeHG", fun idx => sbdCopyOneIntEdgeHG (idx "sbdCopyEdgeShifted")),
    ("sbdCopyOneIntEdge", fun idx =>
      sbdCopyOneIntEdge (idx "sbdCopyOneIntEdgeMeta") (idx "sbdCopyOneIntEdgeHG")),
    ("sbdCopyIntEdges", fun idx => sbdCopyIntEdges (idx "sbdCopyOneIntEdge")),
    ("sbdRewireOneLeaf", fun idx =>
      sbdRewireOneLeaf (idx "sbdCopyEdgeShifted") (idx "hgDelEdge") (idx "sbdLinkHalf")),
    ("sbdRewireLeaves", fun idx => sbdRewireLeaves (idx "sbdRewireOneLeaf")),
    ("sbdSubtreeBfs", fun _ => sbdSubtreeBfs),
    ("sbdDeactPickRoot", fun _ => sbdDeactPickRoot),
    ("sbdRecomputeSubtreePar", fun idx =>
      sbdRecomputeSubtreePar (idx "sbdDeactPickRoot") (idx "sbdSubtreeBfs")),
    ("sbdReplaceCopyVerts", fun idx => sbdReplaceCopyVerts (idx "sbdCopyVertsOffset")),
    ("sbdReplaceCopyNodes", fun idx => sbdReplaceCopyNodes (idx "sbdCopyIntNodes")),
    ("sbdReplaceRecompPar", fun idx => sbdReplaceRecompPar (idx "sbdRecomputeSubtreePar")),
    ("sbdReplaceNode", fun idx =>
      sbdReplaceNode (idx "sbdReplaceCopyVerts") (idx "sbdReplaceCopyNodes")
        (idx "sbdCopyIntEdges") (idx "sbdRewireLeaves") (idx "sbdReplaceRecompPar")),
    -- Sorting, trivial star SBD, and Lemma 13.10 (tubrMult)
    ("tubrInsSort", fun _ => tubrInsSort),
    ("tubrCountPass", fun _ => tubrCountPass),
    ("tubrRadixSort", fun idx => tubrRadixSort (idx "tubrCountPass")),
    ("tubrScanTorso", fun _ => tubrScanTorso),
    ("tubrCopyInc", fun idx => tubrCopyInc (idx "hgAddInc")),
    ("tubrInitStarNodes", fun _ => tubrInitStarNodes),
    ("tubrInitStarEdges", fun _ => tubrInitStarEdges),
    ("tubrClearVMark", fun _ => tubrClearVMark),
    ("tubrLinkStarRoot", fun idx => tubrLinkStarRoot (idx "sbdLinkHalf")),
    ("tubrPopEdges", fun idx =>
      tubrPopEdges (idx "hgAddEdge") (idx "tubrCopyInc") (idx "sbdAddAdhList")),
    ("tubrPopulateTriv", fun idx =>
      tubrPopulateTriv (idx "tubrInitStarNodes") (idx "tubrInitStarEdges")
        (idx "tubrLinkStarRoot") (idx "tubrPopEdges") (idx "tubrClearVMark")),
    ("tubrKeyEq", fun _ => tubrKeyEq),
    ("tubrMakeEdgeKey", fun idx => tubrMakeEdgeKey (idx "tubrInsSort")),
    ("tubrMultKeys", fun idx => tubrMultKeys (idx "tubrMakeEdgeKey")),
    ("tubrScanRunEnd", fun idx => tubrScanRunEnd (idx "tubrKeyEq")),
    ("tubrEmitRun", fun _ => tubrEmitRun),
    ("tubrMultRuns", fun idx => tubrMultRuns (idx "tubrScanRunEnd") (idx "tubrEmitRun")),
    ("tubrMult", fun idx =>
      tubrMult (idx "tubrMultKeys") (idx "tubrRadixSort")
        (idx "tubrMultRuns") (idx "sbdSplitFamily")),
    -- Internal connectivity and Lemma 13.7 (tubrSmall)
    ("tubrMarkArr", fun _ => tubrMarkArr),
    ("tubrBfsScanVert", fun _ => tubrBfsScanVert),
    ("tubrBfsExpandEdge", fun idx => tubrBfsExpandEdge (idx "tubrBfsScanVert")),
    ("tubrCheckIntConn", fun idx =>
      tubrCheckIntConn (idx "hgComputeBd") (idx "tubrMarkArr") (idx "tubrBfsExpandEdge")),
    ("tubrAllLtSize", fun _ => tubrAllLtSize),
    ("tubrWritePrechip", fun idx => tubrWritePrechip (idx "tubrInsSort")),
    ("tubrSmallFilter", fun idx =>
      tubrSmallFilter (idx "tubrAllLtSize") (idx "tubrCheckIntConn") (idx "tubrWritePrechip")),
    ("tubrSmallEnum", fun idx => tubrSmallEnum (idx "lcChip") (idx "tubrSmallFilter")),
    ("tubrCheckDisj", fun _ => tubrCheckDisj),
    ("tubrCopySlice", fun _ => tubrCopySlice),
    ("tubrMarkEdgeVerts", fun _ => tubrMarkEdgeVerts),
    ("tubrAccumPrechip", fun idx => tubrAccumPrechip (idx "tubrMarkEdgeVerts")),
    ("tubrPackRun", fun idx =>
      tubrPackRun (idx "tubrCheckDisj") (idx "tubrMarkArr")
        (idx "tubrCopySlice") (idx "tubrAccumPrechip")),
    ("tubrSmallPack", fun idx =>
      tubrSmallPack (idx "tubrRadixSort") (idx "tubrScanRunEnd")
        (idx "tubrPackRun") (idx "tubrMarkArr")),
    ("tubrSmall", fun idx =>
      tubrSmall (idx "tubrSmallEnum") (idx "tubrSmallPack") (idx "sbdSplitFamily")),
    -- Lemma 13.11 (tubrBig)
    ("tubrAnyGeSize", fun _ => tubrAnyGeSize),
    ("tubrExtractInc", fun _ => tubrExtractInc),
    ("tubrBigScan", fun idx =>
      tubrBigScan (idx "tubrAnyGeSize") (idx "tubrCheckIntConn") (idx "tubrCopySlice")),
    ("tubrBigFind", fun idx =>
      tubrBigFind (idx "lcChip") (idx "tubrBigScan") (idx "tubrExtractInc")),
    ("tubrMapArr", fun _ => tubrMapArr),
    ("tubrAddVerts", fun idx => tubrAddVerts (idx "hgAddInc")),
    ("tubrDelEdges", fun idx => tubrDelEdges (idx "hgDelEdge")),
    ("tubrInitH0", fun idx =>
      tubrInitH0 (idx "tubrExtractInc") (idx "hgAddEdge") (idx "tubrAddVerts")),
    ("tubrBigSplitStep", fun idx =>
      tubrBigSplitStep (idx "tubrMapArr") (idx "sbdSplit") (idx "tubrDelEdges")
        (idx "hgAddEdge") (idx "tubrAddVerts")),
    ("tubrBig", fun idx =>
      tubrBig (idx "tubrInitH0") (idx "tubrBigFind") (idx "tubrBigSplitStep")),
    -- Outer sweep helpers, phases A/B/C, and Main Lemma 4.7 driver
    ("tubrResetVMark", fun _ => tubrResetVMark),
    ("tubrChipS", fun idx => tubrChipS (idx "lcPow")),
    ("tubrChipH", fun idx => tubrChipH (idx "lcPow")),
    ("tubrLiftVertsSafe", fun _ => tubrLiftVertsSafe),
    ("tubrSwapGMark", fun _ => tubrSwapGMark),
    ("tubrRunBfs", fun idx => tubrRunBfs (idx "saBfs")),
    ("tubrPhaseMult", fun idx =>
      tubrPhaseMult (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark")
        (idx "sbdInit") (idx "tubrPopulateTriv") (idx "tubrMult")
        (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")),
    ("tubrPhaseSmall", fun idx =>
      tubrPhaseSmall (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark")
        (idx "sbdInit") (idx "tubrPopulateTriv") (idx "tubrSmall")
        (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")),
    ("tubrPhaseBig", fun idx =>
      tubrPhaseBig (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark")
        (idx "sbdInit") (idx "hgInit") (idx "tubrPopulateTriv") (idx "tubrBig")
        (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")),
    ("tubrMax", fun _ => tubrMax),
    ("tubrMain", fun idx =>
      tubrMain (idx "tubrMax") (idx "tubrChipS") (idx "tubrChipH")
        (idx "tubrPhaseMult") (idx "tubrPhaseSmall") (idx "tubrPhaseBig"))]⟩

theorem tubrExtMod_noRand : tubrExtMod.NoRand := by
  unfold tubrExtMod
  wram_no_rand

theorem tubrMod_noRand : tubrMod.NoRand := by
  unfold tubrMod
  wram_no_rand

/-! ## Tighter-constant wrappers for `hgAddInc` (180) and `sbdLinkHalf` (60) -/

private lemma hgAddInc_meets_180 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hgAddInc) :
    Meets w p f ((hgAddIncSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨L, S, e, v⟩ with hV he hv hv_not hcapI hdesc hhdr hvD hvH heS heH hiV hiE hviP hviN heiN htot hdv hse
  have hres := S.addInc_valid hV he hv hv_not hcapI
  have he_lt := (hV.mem_edges_iff.mp he).1
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have hlen_vD := hV.len_vDeg
  have hlen_vH := hV.len_vIncHead
  have hlen_eS := hV.len_eSize
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_iE := hV.len_incE
  have hlen_viP := hV.len_viPrev
  have hlen_viN := hV.len_viNext
  have hlen_eiN := hV.len_eiNext
  have hvOld_lt : S.vIncHead.getD v 0 < S.capI := by
    obtain ⟨hdll, _, _⟩ := hV.vDLL v hv
    cases hvs : S.vSlots v with
    | nil =>
      have : S.vIncHead.getD v 0 = 0 := by rw [hdll.head_eq, hvs]; rfl
      wr_omega
    | cons a as =>
      have : S.vIncHead.getD v 0 = a := by rw [hdll.head_eq, hvs]; rfl
      rw [this]
      exact lt_of_lt_of_le (hdll.bounds a (hvs ▸ List.mem_cons_self ..)).2 hV.incNext_le
  have hvH_g : S.vIncHead[v]'(by wr_omega) = S.vIncHead.getD v 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have hvD_g : S.vDeg[v]'(by wr_omega) = S.vDeg.getD v 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have heS_g : S.eSize[e]'(by wr_omega) = S.eSize.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  unfold hgAssn
  rw [tubr_hg_desc_eq, hg_list_four]
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [hvH_g] at hvOld
  sep_step -- if 0 < vOld
  · sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    rw [hvD_g] at hd; rw [heH_g] at heOld; rw [heS_g] at hsz
    have hviP_eq : ((S.viPrev.set S.incNext 0).set (S.vIncHead.getD v 0) S.incNext) =
        (S.addInc e v).viPrev := by
      dsimp only [HGState.addInc]; split_ifs <;> first | rfl | wr_omega
    sep_apply (congrArg (Assn.list L.viPrevP) hviP_eq)
    sep_apply (tubr_hg_desc_eq L).symm
    sep_apply (hg_list_four L.hdrP S.edgeNext (S.incNext + 1) S.numEdges (S.totalInc + 1)).symm
    subst hvOld hd heOld hsz
    have hreasm : Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext + 1, S.numEdges, S.totalInc + 1] *
        Assn.list L.vDegP (S.vDeg.set v (S.vDeg.getD v 0 + 1)) *
        Assn.list L.vIncHeadP (S.vIncHead.set v S.incNext) *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP (S.eSize.set e (S.eSize.getD e 0 + 1)) *
        Assn.list L.eIncHeadP (S.eIncHead.set e S.incNext) *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP (S.incV.set S.incNext v) *
        Assn.list L.incEP (S.incE.set S.incNext e) * Assn.list L.viPrevP (S.addInc e v).viPrev *
        Assn.list L.viNextP (S.viNext.set S.incNext (S.vIncHead.getD v 0)) *
        Assn.list L.eiNextP (S.eiNext.set S.incNext (S.eIncHead.getD e 0)) =
        hgAssn L (S.addInc e v) := rfl
    sep_apply hreasm
    sep_run
    exact hres.1
  · sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    rw [hvD_g] at hd; rw [heH_g] at heOld; rw [heS_g] at hsz
    have hviP_eq : S.viPrev.set S.incNext 0 = (S.addInc e v).viPrev := by
      dsimp only [HGState.addInc]; split_ifs <;> first | rfl | wr_omega
    sep_apply (congrArg (Assn.list L.viPrevP) hviP_eq)
    sep_apply (tubr_hg_desc_eq L).symm
    sep_apply (hg_list_four L.hdrP S.edgeNext (S.incNext + 1) S.numEdges (S.totalInc + 1)).symm
    subst hvOld hd heOld hsz
    have hreasm : Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext + 1, S.numEdges, S.totalInc + 1] *
        Assn.list L.vDegP (S.vDeg.set v (S.vDeg.getD v 0 + 1)) *
        Assn.list L.vIncHeadP (S.vIncHead.set v S.incNext) *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP (S.eSize.set e (S.eSize.getD e 0 + 1)) *
        Assn.list L.eIncHeadP (S.eIncHead.set e S.incNext) *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP (S.incV.set S.incNext v) *
        Assn.list L.incEP (S.incE.set S.incNext e) * Assn.list L.viPrevP (S.addInc e v).viPrev *
        Assn.list L.viNextP (S.viNext.set S.incNext (S.vIncHead.getD v 0)) *
        Assn.list L.eiNextP (S.eiNext.set S.incNext (S.eIncHead.getD e 0)) =
        hgAssn L (S.addInc e v) := rfl
    sep_apply hreasm
    sep_run
    exact hres.1

private lemma sbdLinkHalf_meets_60 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdLinkHalf) :
    Meets w p f ((sbdLinkHalfSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨nEdgeHead, hNode, hPrev, hNext, capH, t, h, slots⟩
    with ht_lt hh_hn hh_pos hh_cap hh_not hpl hnl hdll heh hhn hhp hhx
  have hh_p : h < hPrev.length := lt_of_lt_of_le hh_cap hpl
  have hh_n : h < hNext.length := lt_of_lt_of_le hh_cap hnl
  have hold_g : nEdgeHead.getD t 0 = nEdgeHead[t]'ht_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]; rfl
  wr_set old := nEdgeHead.getD t 0
  have hold_mem : 0 < old → old ∈ slots := fun hpos => by
    rw [hdll.head_eq] at hpos ⊢
    cases hslots : slots with
    | nil => simp [hslots] at hpos
    | cons s _ => exact List.mem_cons_self
  have hcons := hdll.cons_fresh hh_pos hh_cap hh_not hpl hnl
  sep_step; rw [← hold_g]
  sep_step; sep_step; sep_step; sep_step
  · have hold_p : old < hPrev.length := lt_of_lt_of_le (hdll.bounds old (hold_mem hcond)).2 hpl
    have hc : ValidDLL h ((hPrev.set h 0).set old h) (hNext.set h old) capH (h :: slots) := by
      have hne : ¬ (nEdgeHead.getD t 0 == 0) = true := by
        rw [beq_iff_eq]; intro heq; have : 0 < nEdgeHead.getD t 0 := hcond; wr_omega
      have h1 : ValidDLL h (if (nEdgeHead.getD t 0 == 0) = true then hPrev.set h 0
          else (hPrev.set h 0).set (nEdgeHead.getD t 0) h) (hNext.set h (nEdgeHead.getD t 0))
          capH (h :: slots) := hcons
      simp only [hne] at h1; exact h1
    sep_run
    · rw [hg_getD_set_self ht_lt]; exact hc
    · intro x hx1 hx2
      have hx_old : old ≠ x := fun heq => hx2 (heq ▸ hold_mem hcond)
      exact ⟨by rw [hg_getD_set_ne hx_old, hg_getD_set_ne (Ne.symm hx1)],
             hg_getD_set_ne (Ne.symm hx1)⟩
  · have hc : ValidDLL h (hPrev.set h 0) (hNext.set h old) capH (h :: slots) := by
      have heq : (nEdgeHead.getD t 0 == 0) = true := by
        rw [beq_iff_eq]; have : nEdgeHead.getD t 0 ≤ 0 := hcond; wr_omega
      have h1 : ValidDLL h (if (nEdgeHead.getD t 0 == 0) = true then hPrev.set h 0
          else (hPrev.set h 0).set (nEdgeHead.getD t 0) h) (hNext.set h (nEdgeHead.getD t 0))
          capH (h :: slots) := hcons
      simp only [heq, ↓reduceIte] at h1; exact h1
    sep_run
    · rw [hg_getD_set_self ht_lt]; exact hc

/-! ## Module correctness and running-time theorems -/

set_option maxHeartbeats 1600000 in
/-- **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)** (module theorem, exact cost):
in every program placing `arrayMod` and `tubrMod`, `tubrMain` meets `tubrMainSpec` in deterministic
time `tubrMainCost |E(G)| k r`. -/
theorem tubrMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hext : tubrExtMod.Placed p idx) (hp : tubrMod.Placed p idx) :
    Meets w p (idx "tubrMain") ((tubrMainSpec w).withCost fun I _ =>
      tubrMainCost I.G.edges.card I.k I.r) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by simp [arrayMod]))
  -- Hypergraph primitives
  have hHgInit := hgInit_meets (w := w) (hp.get (n := "hgInit") (b := fun _ => hgInit) (by simp [tubrMod]))
  have hHgAddE := hgAddEdge_meets (w := w) (hp.get (n := "hgAddEdge") (b := fun _ => hgAddEdge) (by simp [tubrMod]))
  have hHgAddI := hgAddInc_meets (w := w) (hp.get (n := "hgAddInc") (b := fun _ => hgAddInc) (by simp [tubrMod]))
  have hHgAddI180 := hgAddInc_meets_180 (w := w) (hp.get (n := "hgAddInc") (b := fun _ => hgAddInc) (by simp [tubrMod]))
  have hHgUnl := hgUnlinkSlot_meets (w := w) (hp.get (n := "hgUnlinkSlot") (b := fun _ => hgUnlinkSlot) (by simp [tubrMod]))
  have hHgDel := hgDelEdge_meets
    (hp.get (n := "hgDelEdge") (b := fun idx => hgDelEdge (idx "hgUnlinkSlot")) (by simp [tubrMod])) hHgUnl
  have hHgMkE := hgMarkEdge_meets (w := w) (hp.get (n := "hgMarkEdge") (b := fun _ => hgMarkEdge) (by simp [tubrMod]))
  have hHgCol := hgCollectBd_meets (w := w) (hp.get (n := "hgCollectBd") (b := fun _ => hgCollectBd) (by simp [tubrMod]))
  have hHgBd := hgComputeBd_meets
    (hp.get (n := "hgComputeBd") (b := fun idx => hgComputeBd (idx "hgMarkEdge") (idx "hgCollectBd")) (by simp [tubrMod]))
    hHgMkE hHgCol
  have hHgAddL := hgAddIncList_meets
    (hp.get (n := "hgAddIncList") (b := fun idx => hgAddIncList (idx "hgAddInc")) (by simp [tubrMod])) hHgAddI
  have hHgMkC := hgMarkCompact_meets (w := w) (hp.get (n := "hgMarkCompact") (b := fun _ => hgMarkCompact) (by simp [tubrMod]))
  have hHgClr := hgClearMarks_meets (w := w) (hp.get (n := "hgClearMarks") (b := fun _ => hgClearMarks) (by simp [tubrMod]))
  -- Dynamic SBD primitives
  have hSbdInit := sbdInit_meets
    (hp.get (n := "sbdInit") (b := fun idx => sbdInit (idx "hgInit")) (by simp [tubrMod])) hHgInit
  have hSbdUnl := sbdUnlinkHalf_meets (w := w) (hp.get (n := "sbdUnlinkHalf") (b := fun _ => sbdUnlinkHalf) (by simp [tubrMod]))
  have hSbdLnk := sbdLinkHalf_meets (w := w) (hp.get (n := "sbdLinkHalf") (b := fun _ => sbdLinkHalf) (by simp [tubrMod]))
  have hSbdLnk60 := sbdLinkHalf_meets_60 (w := w) (hp.get (n := "sbdLinkHalf") (b := fun _ => sbdLinkHalf) (by simp [tubrMod]))
  have hSbdAdh := sbdAddAdhList_meets (w := w) (hp.get (n := "sbdAddAdhList") (b := fun _ => sbdAddAdhList) (by simp [tubrMod]))
  have hSaBfs := SBDState.saBfs_meets (w := w) (hext.get (n := "saBfs") (b := fun _ => saBfs) (by simp [tubrExtMod]))
  have hSbdClrG := sbdClearGlobMarks_meets (w := w) (hp.get (n := "sbdClearGlobMarks") (b := fun _ => sbdClearGlobMarks) (by simp [tubrMod]))
  have hSbdCopyG := sbdCopyEdgeGlob_meets
    (hp.get (n := "sbdCopyEdgeGlob") (b := fun idx => sbdCopyEdgeGlob (idx "hgAddInc")) (by simp [tubrMod])) hHgAddI
  have hSbdMapG := sbdMapGlobList_meets (w := w) (hp.get (n := "sbdMapGlobList") (b := fun _ => sbdMapGlobList) (by simp [tubrMod]))
  have hSbdChkP := sbdCheckParMoved_meets (w := w) (hp.get (n := "sbdCheckParMoved") (b := fun _ => sbdCheckParMoved) (by simp [tubrMod]))
  have hSpArena := sbdSplitSetupArena_meets
    (hp.get (n := "sbdSplitSetupArena") (b := fun idx => sbdSplitSetupArena (idx "hgAddEdge") (idx "hgAddIncList") (idx "sbdCopyEdgeGlob")) (by simp [tubrMod]))
    hHgAddE hHgAddL hSbdCopyG
  have hSpSetup := sbdSplitSetup_meets
    (hp.get (n := "sbdSplitSetup") (b := fun idx => sbdSplitSetup (idx "hgComputeBd") (idx "sbdMapGlobList") (idx "sbdAddAdhList") (idx "sbdLinkHalf") (idx "sbdSplitSetupArena")) (by simp [tubrMod]))
    hHgBd hSbdMapG hSbdAdh hSbdLnk hSpArena
  have hSpMove := sbdSplitMoveLoop_meets
    (hp.get (n := "sbdSplitMoveLoop") (b := fun idx => sbdSplitMoveLoop (idx "sbdCheckParMoved") (idx "hgAddEdge") (idx "sbdCopyEdgeGlob") (idx "sbdUnlinkHalf") (idx "sbdLinkHalf") (idx "hgDelEdge")) (by simp [tubrMod]))
    hSbdChkP hHgAddE hSbdCopyG hSbdUnl hSbdLnk hHgDel
  have hSpFin := sbdSplitFinalize_meets (w := w) (hp.get (n := "sbdSplitFinalize") (b := fun _ => sbdSplitFinalize) (by simp [tubrMod]))
  have hSplit := sbdSplit_meets
    (hp.get (n := "sbdSplit") (b := fun idx => sbdSplit (idx "sbdSplitSetup") (idx "sbdSplitMoveLoop") (idx "sbdClearGlobMarks") (idx "sbdSplitFinalize")) (by simp [tubrMod]))
    hSpSetup hSpMove hSbdClrG hSpFin
  have hSplitFam := sbdSplitFamily_meets
    (hp.get (n := "sbdSplitFamily") (b := fun idx => sbdSplitFamily (idx "sbdSplit")) (by simp [tubrMod])) hSplit
  have hRepCV0 := sbdCopyVertsOffset_meets (w := w) (hp.get (n := "sbdCopyVertsOffset") (b := fun _ => sbdCopyVertsOffset) (by simp [tubrMod]))
  have hRepCE0 := sbdCopyEdgeShifted_meets
    (hp.get (n := "sbdCopyEdgeShifted") (b := fun idx => sbdCopyEdgeShifted (idx "hgAddEdge") (idx "hgAddInc")) (by simp [tubrMod]))
    hHgAddE hHgAddI180
  have hRepAdh := sbdCopyAdhMapped_meets (w := w) (hp.get (n := "sbdCopyAdhMapped") (b := fun _ => sbdCopyAdhMapped) (by simp [tubrMod]))
  have hRepCN0 := sbdCopyIntNodes_meets (w := w) (hp.get (n := "sbdCopyIntNodes") (b := fun _ => sbdCopyIntNodes) (by simp [tubrMod]))
  have hRepOneM := sbdCopyOneIntEdgeMeta_meets
    (hp.get (n := "sbdCopyOneIntEdgeMeta") (b := fun idx => sbdCopyOneIntEdgeMeta (idx "sbdCopyAdhMapped") (idx "sbdLinkHalf")) (by simp [tubrMod]))
    hRepAdh hSbdLnk60
  have hRepOneH := sbdCopyOneIntEdgeHG_meets
    (hp.get (n := "sbdCopyOneIntEdgeHG") (b := fun idx => sbdCopyOneIntEdgeHG (idx "sbdCopyEdgeShifted")) (by simp [tubrMod]))
    hRepCE0
  have hRepOne := sbdCopyOneIntEdge_meets
    (hp.get (n := "sbdCopyOneIntEdge") (b := fun idx => sbdCopyOneIntEdge (idx "sbdCopyOneIntEdgeMeta") (idx "sbdCopyOneIntEdgeHG")) (by simp [tubrMod]))
    hRepOneM hRepOneH
  have hRepEdges := sbdCopyIntEdges_meets
    (hp.get (n := "sbdCopyIntEdges") (b := fun idx => sbdCopyIntEdges (idx "sbdCopyOneIntEdge")) (by simp [tubrMod]))
    hRepOne
  have hRepRew1 := sbdRewireOneLeaf_meets
    (hp.get (n := "sbdRewireOneLeaf") (b := fun idx => sbdRewireOneLeaf (idx "sbdCopyEdgeShifted") (idx "hgDelEdge") (idx "sbdLinkHalf")) (by simp [tubrMod]))
    hRepCE0 hHgDel hSbdLnk60
  have hRepRew := sbdRewireLeaves_meets
    (hp.get (n := "sbdRewireLeaves") (b := fun idx => sbdRewireLeaves (idx "sbdRewireOneLeaf")) (by simp [tubrMod]))
    hRepRew1
  have hRepBfs := sbdSubtreeBfs_meets (w := w) (hp.get (n := "sbdSubtreeBfs") (b := fun _ => sbdSubtreeBfs) (by simp [tubrMod]))
  have hRepPick := sbdDeactPickRoot_meets (w := w) (hp.get (n := "sbdDeactPickRoot") (b := fun _ => sbdDeactPickRoot) (by simp [tubrMod]))
  have hRepPar0 := sbdRecomputeSubtreePar_meets
    (hp.get (n := "sbdRecomputeSubtreePar") (b := fun idx => sbdRecomputeSubtreePar (idx "sbdDeactPickRoot") (idx "sbdSubtreeBfs")) (by simp [tubrMod]))
    hRepPick hRepBfs
  have hRepCV := sbdReplaceCopyVerts_meets
    (hp.get (n := "sbdReplaceCopyVerts") (b := fun idx => sbdReplaceCopyVerts (idx "sbdCopyVertsOffset")) (by simp [tubrMod])) hRepCV0
  have hRepCN := sbdReplaceCopyNodes_meets
    (hp.get (n := "sbdReplaceCopyNodes") (b := fun idx => sbdReplaceCopyNodes (idx "sbdCopyIntNodes")) (by simp [tubrMod])) hRepCN0
  have hRepPar := sbdReplaceRecompPar_meets
    (hp.get (n := "sbdReplaceRecompPar") (b := fun idx => sbdReplaceRecompPar (idx "sbdRecomputeSubtreePar")) (by simp [tubrMod])) hRepPar0
  have hRepNode := sbdReplaceNode_meets
    (hp.get (n := "sbdReplaceNode") (b := fun idx => sbdReplaceNode (idx "sbdReplaceCopyVerts") (idx "sbdReplaceCopyNodes") (idx "sbdCopyIntEdges") (idx "sbdRewireLeaves") (idx "sbdReplaceRecompPar")) (by simp [tubrMod]))
    hRepCV hRepCN hRepEdges hRepRew hRepPar
  -- Local chip enumeration (Korhonen Lemma 7.3)
  have hLcPow := lcPow_meets (w := w) (hext.get (n := "lcPow") (b := fun _ => lcPow) (by simp [tubrExtMod]))
  have hLcFni := lcFindNotIn_meets (w := w) (hext.get (n := "lcFindNotIn") (b := fun _ => lcFindNotIn) (by simp [tubrExtMod]))
  have hLcEmit := lcEmit_meets (w := w) (hext.get (n := "lcEmit") (b := fun _ => lcEmit) (by simp [tubrExtMod]))
  have hLcNext := lcNext_meets (w := w) (hext.get (n := "lcNext") (b := fun _ => lcNext) (by simp [tubrExtMod]))
  have hLcMkL := lcMarkList_meets (w := w) (hext.get (n := "lcMarkList") (b := fun _ => lcMarkList) (by simp [tubrExtMod]))
  have hLcDeg := lcDeg_meets (w := w) (hext.get (n := "lcDeg") (b := fun _ => lcDeg) (by simp [tubrExtMod]))
  have hLcPref := lcIncPrefix_meets (w := w) (hext.get (n := "lcIncPrefix") (b := fun _ => lcIncPrefix) (by simp [tubrExtMod]))
  have hLcApp := lcAppendInc_meets
    (hext.get (n := "lcAppendInc") (b := fun idx => lcAppendInc (idx "lcMarkList")) (by simp [tubrExtMod])) hLcMkL
  have hLcCnt := lcCount_meets
    (hext.get (n := "lcCount") (b := fun idx => lcCount (idx "lcNext")) (by simp [tubrExtMod])) hLcNext
  have hLcArg := lcArgMax_meets (w := w) (hext.get (n := "lcArgMax") (b := fun _ => lcArgMax) (by simp [tubrExtMod]))
  have hLcFlt := lcFilter_meets
    (hext.get (n := "lcFilter") (b := fun idx => lcFilter (idx "lcNext")) (by simp [tubrExtMod])) hLcNext
  have hLcRds := lcRounds_meets
    (hext.get (n := "lcRounds") (b := fun idx => lcRounds (idx "lcCount") (idx "lcArgMax") (idx "lcFilter")) (by simp [tubrExtMod]))
    hLcCnt hLcArg hLcFlt
  have hLcViol := lcViol_meets
    (hext.get (n := "lcViol") (b := fun idx => lcViol (idx "hgComputeBd") (idx "hgMarkCompact") (idx "hgClearMarks") (idx "copy") (idx "lcRounds")) (by simp [tubrExtMod]))
    hHgBd hHgMkC hHgClr hcopy hLcRds
  have hLcPick := lcPick_meets
    (hext.get (n := "lcPick") (b := fun idx => lcPick (idx "lcFindNotIn") (idx "lcEmit")) (by simp [tubrExtMod]))
    hLcFni hLcEmit
  have hLcLeaf := lcLeaf_meets
    (hext.get (n := "lcLeaf") (b := fun idx => lcLeaf (idx "hgComputeBd") (idx "lcViol") (idx "lcPick")) (by simp [tubrExtMod]))
    hHgBd hLcViol hLcPick
  have hLcSec := lcSecond_meets
    (hext.get (n := "lcSecond") (b := fun idx => lcSecond (idx "lcDeg") (idx "lcIncPrefix") (idx "lcViol") (idx "lcAppendInc")) (by simp [tubrExtMod]))
    hLcDeg hLcPref hLcViol hLcApp
  have hLcRec := lcRec_meets
    (hext.get (n := "lcRec") (b := fun idx => lcRec (idx "lcLeaf") (idx "lcTail") (idx "lcRec")) (by simp [tubrExtMod]))
    (hext.get (n := "lcTail") (b := fun idx => lcTail (idx "lcSecond") (idx "lcRec")) (by simp [tubrExtMod]))
    hLcLeaf hLcSec
  have hLcChip := lcChip_meets
    (hext.get (n := "lcChip") (b := fun idx => lcChip (idx "lcPow") (idx "lcRec")) (by simp [tubrExtMod]))
    hLcPow hLcRec
  -- Sorting, trivial star SBD, and Lemma 13.10 (tubrMult)
  have hIns := tubrInsSort_meets (w := w) (hp.get (n := "tubrInsSort") (b := fun _ => tubrInsSort) (by simp [tubrMod]))
  have hCntP := tubrCountPass_meets (w := w) (hp.get (n := "tubrCountPass") (b := fun _ => tubrCountPass) (by simp [tubrMod]))
  have hRadix := tubrRadixSort_meets
    (hp.get (n := "tubrRadixSort") (b := fun idx => tubrRadixSort (idx "tubrCountPass")) (by simp [tubrMod])) hCntP
  have hScan := tubrScanTorso_meets (w := w) (hp.get (n := "tubrScanTorso") (b := fun _ => tubrScanTorso) (by simp [tubrMod]))
  have hCopyI := tubrCopyInc_meets
    (hp.get (n := "tubrCopyInc") (b := fun idx => tubrCopyInc (idx "hgAddInc")) (by simp [tubrMod])) hHgAddI
  have hInitN := tubrInitStarNodes_meets (w := w) (hp.get (n := "tubrInitStarNodes") (b := fun _ => tubrInitStarNodes) (by simp [tubrMod]))
  have hInitE := tubrInitStarEdges_meets (w := w) (hp.get (n := "tubrInitStarEdges") (b := fun _ => tubrInitStarEdges) (by simp [tubrMod]))
  have hClrVM := tubrClearVMark_meets (w := w) (hp.get (n := "tubrClearVMark") (b := fun _ => tubrClearVMark) (by simp [tubrMod]))
  have hLnkR := tubrLinkStarRoot_meets
    (hp.get (n := "tubrLinkStarRoot") (b := fun idx => tubrLinkStarRoot (idx "sbdLinkHalf")) (by simp [tubrMod])) hSbdLnk
  have hPopE := tubrPopEdges_meets
    (hp.get (n := "tubrPopEdges") (b := fun idx => tubrPopEdges (idx "hgAddEdge") (idx "tubrCopyInc") (idx "sbdAddAdhList")) (by simp [tubrMod]))
    hHgAddE hCopyI hSbdAdh
  have hPopTriv := tubrPopulateTriv_meets
    (hp.get (n := "tubrPopulateTriv") (b := fun idx => tubrPopulateTriv (idx "tubrInitStarNodes") (idx "tubrInitStarEdges") (idx "tubrLinkStarRoot") (idx "tubrPopEdges") (idx "tubrClearVMark")) (by simp [tubrMod]))
    hInitN hInitE hLnkR hPopE hClrVM
  have hKeyEq := tubrKeyEq_meets (w := w) (hp.get (n := "tubrKeyEq") (b := fun _ => tubrKeyEq) (by simp [tubrMod]))
  have hMkKey := tubrMakeEdgeKey_meets
    (hp.get (n := "tubrMakeEdgeKey") (b := fun idx => tubrMakeEdgeKey (idx "tubrInsSort")) (by simp [tubrMod])) hIns
  have hMKeys := tubrMultKeys_meets
    (hp.get (n := "tubrMultKeys") (b := fun idx => tubrMultKeys (idx "tubrMakeEdgeKey")) (by simp [tubrMod])) hMkKey
  have hScanR := tubrScanRunEnd_meets
    (hp.get (n := "tubrScanRunEnd") (b := fun idx => tubrScanRunEnd (idx "tubrKeyEq")) (by simp [tubrMod])) hKeyEq
  have hEmitR := tubrEmitRun_meets (w := w) (hp.get (n := "tubrEmitRun") (b := fun _ => tubrEmitRun) (by simp [tubrMod]))
  have hMRuns := tubrMultRuns_meets
    (hp.get (n := "tubrMultRuns") (b := fun idx => tubrMultRuns (idx "tubrScanRunEnd") (idx "tubrEmitRun")) (by simp [tubrMod]))
    hScanR hEmitR
  have hMult := tubrMult_meets
    (hp.get (n := "tubrMult") (b := fun idx => tubrMult (idx "tubrMultKeys") (idx "tubrRadixSort") (idx "tubrMultRuns") (idx "sbdSplitFamily")) (by simp [tubrMod]))
    hMKeys hRadix hMRuns hSplitFam
  -- Internal connectivity and Lemma 13.7 (tubrSmall)
  have hMkArr := tubrMarkArr_meets (w := w) (hp.get (n := "tubrMarkArr") (b := fun _ => tubrMarkArr) (by simp [tubrMod]))
  have hBfsSV := tubrBfsScanVert_meets (w := w) (hp.get (n := "tubrBfsScanVert") (b := fun _ => tubrBfsScanVert) (by simp [tubrMod]))
  have hBfsEE := tubrBfsExpandEdge_meets
    (hp.get (n := "tubrBfsExpandEdge") (b := fun idx => tubrBfsExpandEdge (idx "tubrBfsScanVert")) (by simp [tubrMod])) hBfsSV
  have hChkIC := tubrCheckIntConn_meets
    (hp.get (n := "tubrCheckIntConn") (b := fun idx => tubrCheckIntConn (idx "hgComputeBd") (idx "tubrMarkArr") (idx "tubrBfsExpandEdge")) (by simp [tubrMod]))
    hHgBd hMkArr hBfsEE
  have hAllLt := tubrAllLtSize_meets (w := w) (hp.get (n := "tubrAllLtSize") (b := fun _ => tubrAllLtSize) (by simp [tubrMod]))
  have hWrPc := tubrWritePrechip_meets
    (hp.get (n := "tubrWritePrechip") (b := fun idx => tubrWritePrechip (idx "tubrInsSort")) (by simp [tubrMod])) hIns
  have hSmFlt := tubrSmallFilter_meets
    (hp.get (n := "tubrSmallFilter") (b := fun idx => tubrSmallFilter (idx "tubrAllLtSize") (idx "tubrCheckIntConn") (idx "tubrWritePrechip")) (by simp [tubrMod]))
    hAllLt hChkIC hWrPc
  have hSmEnum := tubrSmallEnum_meets
    (hp.get (n := "tubrSmallEnum") (b := fun idx => tubrSmallEnum (idx "lcChip") (idx "tubrSmallFilter")) (by simp [tubrMod]))
    hLcChip hSmFlt
  have hChkD := tubrCheckDisj_meets (w := w) (hp.get (n := "tubrCheckDisj") (b := fun _ => tubrCheckDisj) (by simp [tubrMod]))
  have hCpySl := tubrCopySlice_meets (w := w) (hp.get (n := "tubrCopySlice") (b := fun _ => tubrCopySlice) (by simp [tubrMod]))
  have hMkEV := tubrMarkEdgeVerts_meets (w := w) (hp.get (n := "tubrMarkEdgeVerts") (b := fun _ => tubrMarkEdgeVerts) (by simp [tubrMod]))
  have hAccum := tubrAccumPrechip_meets
    (hp.get (n := "tubrAccumPrechip") (b := fun idx => tubrAccumPrechip (idx "tubrMarkEdgeVerts")) (by simp [tubrMod])) hMkEV
  have hPackR := tubrPackRun_meets
    (hp.get (n := "tubrPackRun") (b := fun idx => tubrPackRun (idx "tubrCheckDisj") (idx "tubrMarkArr") (idx "tubrCopySlice") (idx "tubrAccumPrechip")) (by simp [tubrMod]))
    hChkD hMkArr hCpySl hAccum
  have hSmPack := tubrSmallPack_meets
    (hp.get (n := "tubrSmallPack") (b := fun idx => tubrSmallPack (idx "tubrRadixSort") (idx "tubrScanRunEnd") (idx "tubrPackRun") (idx "tubrMarkArr")) (by simp [tubrMod]))
    hRadix (hScanR.withCost_mono fun _ _ => by wr_omega) hPackR hMkArr
  have hSmall := tubrSmall_meets
    (hp.get (n := "tubrSmall") (b := fun idx => tubrSmall (idx "tubrSmallEnum") (idx "tubrSmallPack") (idx "sbdSplitFamily")) (by simp [tubrMod]))
    hSmEnum hSmPack hSplitFam
  -- Lemma 13.11 (tubrBig)
  have hAnyGe := tubrAnyGeSize_meets (w := w) (hp.get (n := "tubrAnyGeSize") (b := fun _ => tubrAnyGeSize) (by simp [tubrMod]))
  have hExtI := tubrExtractInc_meets (w := w) (hp.get (n := "tubrExtractInc") (b := fun _ => tubrExtractInc) (by simp [tubrMod]))
  have hBgScan := tubrBigScan_meets
    (hp.get (n := "tubrBigScan") (b := fun idx => tubrBigScan (idx "tubrAnyGeSize") (idx "tubrCheckIntConn") (idx "tubrCopySlice")) (by simp [tubrMod]))
    hAnyGe hChkIC hCpySl
  have hBgFind := tubrBigFind_meets
    (hp.get (n := "tubrBigFind") (b := fun idx => tubrBigFind (idx "lcChip") (idx "tubrBigScan") (idx "tubrExtractInc")) (by simp [tubrMod]))
    hLcChip hBgScan hExtI
  have hMapA := tubrMapArr_meets (w := w) (hp.get (n := "tubrMapArr") (b := fun _ => tubrMapArr) (by simp [tubrMod]))
  have hAddV := tubrAddVerts_meets
    (hp.get (n := "tubrAddVerts") (b := fun idx => tubrAddVerts (idx "hgAddInc")) (by simp [tubrMod])) hHgAddI
  have hDelE := tubrDelEdges_meets
    (hp.get (n := "tubrDelEdges") (b := fun idx => tubrDelEdges (idx "hgDelEdge")) (by simp [tubrMod])) hHgDel
  have hInitH0 := tubrInitH0_meets
    (hp.get (n := "tubrInitH0") (b := fun idx => tubrInitH0 (idx "tubrExtractInc") (idx "hgAddEdge") (idx "tubrAddVerts")) (by simp [tubrMod]))
    hExtI hHgAddE hAddV
  have hBgStep := tubrBigSplitStep_meets
    (hp.get (n := "tubrBigSplitStep") (b := fun idx => tubrBigSplitStep (idx "tubrMapArr") (idx "sbdSplit") (idx "tubrDelEdges") (idx "hgAddEdge") (idx "tubrAddVerts")) (by simp [tubrMod]))
    hMapA hSplit hDelE hHgAddE hAddV
  have hBig := tubrBig_meets
    (hp.get (n := "tubrBig") (b := fun idx => tubrBig (idx "tubrInitH0") (idx "tubrBigFind") (idx "tubrBigSplitStep")) (by simp [tubrMod]))
    hInitH0 hBgFind hBgStep
  -- Outer sweep helpers, phases A/B/C, and Main Lemma 4.7 driver
  have hRstVM := tubrResetVMark_meets (w := w) (hp.get (n := "tubrResetVMark") (b := fun _ => tubrResetVMark) (by simp [tubrMod]))
  have hChipS := tubrChipS_meets
    (hp.get (n := "tubrChipS") (b := fun idx => tubrChipS (idx "lcPow")) (by simp [tubrMod])) hLcPow
  have hChipH := tubrChipH_meets
    (hp.get (n := "tubrChipH") (b := fun idx => tubrChipH (idx "lcPow")) (by simp [tubrMod])) hLcPow
  have hLift := tubrLiftVertsSafe_meets (w := w) (hp.get (n := "tubrLiftVertsSafe") (b := fun _ => tubrLiftVertsSafe) (by simp [tubrMod]))
  have hSwap := tubrSwapGMark_meets (w := w) (hp.get (n := "tubrSwapGMark") (b := fun _ => tubrSwapGMark) (by simp [tubrMod]))
  have hRunBfs := tubrRunBfs_meets
    (hp.get (n := "tubrRunBfs") (b := fun idx => tubrRunBfs (idx "saBfs")) (by simp [tubrMod])) hSaBfs
  have hPhM := tubrPhaseMult_meets
    (hp.get (n := "tubrPhaseMult") (b := fun idx => tubrPhaseMult (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark") (idx "sbdInit") (idx "tubrPopulateTriv") (idx "tubrMult") (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")) (by simp [tubrMod]))
    hRunBfs hScan hRstVM hSbdInit hPopTriv hMult hLift hSwap hRepNode
  have hPhS := tubrPhaseSmall_meets
    (hp.get (n := "tubrPhaseSmall") (b := fun idx => tubrPhaseSmall (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark") (idx "sbdInit") (idx "tubrPopulateTriv") (idx "tubrSmall") (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")) (by simp [tubrMod]))
    hRunBfs hScan hRstVM hSbdInit hPopTriv hSmall hLift hSwap hRepNode
  have hPhB := tubrPhaseBig_meets
    (hp.get (n := "tubrPhaseBig") (b := fun idx => tubrPhaseBig (idx "tubrRunBfs") (idx "tubrScanTorso") (idx "tubrResetVMark") (idx "sbdInit") (idx "hgInit") (idx "tubrPopulateTriv") (idx "tubrBig") (idx "tubrLiftVertsSafe") (idx "tubrSwapGMark") (idx "sbdReplaceNode")) (by simp [tubrMod]))
    hRunBfs hScan hRstVM hSbdInit hHgInit hPopTriv hBig hLift hSwap hRepNode
  have hMax := tubrMax_meets (w := w) (hp.get (n := "tubrMax") (b := fun _ => tubrMax) (by simp [tubrMod]))
  exact tubrMain_meets
    (hp.get (n := "tubrMain") (b := fun idx => tubrMain (idx "tubrMax") (idx "tubrChipS") (idx "tubrChipH") (idx "tubrPhaseMult") (idx "tubrPhaseSmall") (idx "tubrPhaseBig")) (by simp [tubrMod]))
    hMax hChipS hChipH hPhM hPhS hPhB

end MinorDecomp
