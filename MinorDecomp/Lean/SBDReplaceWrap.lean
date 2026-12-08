module

public import MinorDecomp.Lean.SBDReplaceMath
import MinorDecomp.Wram.FastArithHook

/-!
# Descriptor wrappers for node replacement (Korhonen, Lemma 8.5)

The program of Lemma 8.5 (`sbdReplaceNode`, in `MinorDecomp/Lean/SBDReplace.lean`) runs five
phases on the store of `𝒯` and the store of `𝒯_t`. Three of the phases are procedures that take
raw array pointers. This file wraps each of them in a procedure that reads those pointers from
the descriptors of the two stores, so that the program of Lemma 8.5 passes only descriptors:

* `sbdReplaceCopyVerts` copies the vertex map of `𝒯_t` behind the vertex map of `𝒯`, in
  `O(|V(torso(t))| + 1)` steps (it calls `sbdCopyVertsOffset`);
* `sbdReplaceCopyNodes` copies the internal nodes of `𝒯_t` into fresh nodes of `𝒯`, in
  `O(|V(T_t)| + 1)` steps (it calls `sbdCopyIntNodes`);
* `sbdReplaceRecompPar` recomputes the parent pointers in the new subtree, in time linear in the
  sum of the degrees of the new nodes (it calls `sbdRecomputeSubtreePar`).

Each wrapper is proved by opening the descriptor of the store, calling the inner procedure by its
specification, and closing the descriptor again.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Heap helpers -/

private lemma sbd_list_23_rep (L : SBDLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.hgL.descP) *
      (L.descP + 2 ↦ L.nActiveP) * (L.descP + 3 ↦ L.nIsLeafP) *
      (L.descP + 4 ↦ L.nLeafEdgeP) * (L.descP + 5 ↦ L.nDegP) *
      (L.descP + 6 ↦ L.nSizeP) * (L.descP + 7 ↦ L.nParEdgeP) *
      (L.descP + 8 ↦ L.nEdgeHeadP) * (L.descP + 9 ↦ L.teActiveP) *
      (L.descP + 10 ↦ L.teAdhHeadP) * (L.descP + 11 ↦ L.teAdhLenP) *
      (L.descP + 12 ↦ L.hNodeP) * (L.descP + 13 ↦ L.hOppP) *
      (L.descP + 14 ↦ L.hEdgeP) * (L.descP + 15 ↦ L.hPrevP) *
      (L.descP + 16 ↦ L.hNextP) * (L.descP + 17 ↦ L.hTorsoEP) *
      (L.descP + 18 ↦ L.aVertP) * (L.descP + 19 ↦ L.aNextP) *
      (L.descP + 20 ↦ L.vGlobP) * (L.descP + 21 ↦ L.eToHP) *
      (L.descP + 22 ↦ L.gMarkP) := by
  simp only [SBDLayout.descList, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma sbd_list_5_rep (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma sbdArenaAssn_unfold_rep (L : SBDLayout) (S : SBDState) :
    sbdArenaAssn L S =
      hgAssn L.hgL S.hg * Assn.list L.vGlobP S.vGlob *
      Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark := rfl

private lemma copyIntDstAssn_unfold_rep (a b c d e f g : ℕ) (l1 l2 l3 l4 l5 l6 l7 : List ℕ) :
    copyIntDstAssn a b c d e f g l1 l2 l3 l4 l5 l6 l7 =
      Assn.list a l1 * Assn.list b l2 * Assn.list c l3 * Assn.list d l4 *
      Assn.list e l5 * Assn.list f l6 * Assn.list g l7 := rfl

private lemma copyIntSrcAssn_unfold_rep (a b c d : ℕ) (St : SBDState) :
    copyIntSrcAssn a b c d St =
      Assn.list a St.nActive * Assn.list b St.nIsLeaf *
      Assn.list c St.nDeg * Assn.list d St.nSize := rfl

/-! ## Wrapper 1: `sbdReplaceCopyVerts` (`O(St.vNext + 1)`) -/

/-- Wrapper around `sbdCopyVertsOffset` that reads `vOff = S.vNext` and `vCount = St.vNext` from
the SBD descriptors, copies `St.vGlob` mapped through `S.vGlob` into `S.vGlob[vOff..vOff+vCount)`,
updates `S.vNext := vOff + vCount`, and returns `vOff`. -/
wram_def sbdReplaceCopyVerts (copyVertsP : ℕ) (sbdDescP, stDescP) {
  hdrP := mem[sbdDescP]
  vGlobDP := mem[sbdDescP + 20]
  stHdrP := mem[stDescP]
  stVGlobP := mem[stDescP + 20]
  vOff := mem[hdrP + 3]
  vCount := mem[stHdrP + 3]
  x := copyVertsP(vGlobDP, stVGlobP, vOff, vCount)
  mem[hdrP + 3] := vOff + vCount
  return vOff
}

/-- Postcondition relation for `sbdReplaceCopyVerts`. -/
structure CopyVertsPost (S St S' : SBDState) : Prop where
  eq_fields : S' = { S with vNext := S.vNext + St.vNext, vGlob := S'.vGlob }
  len_vGlob : S'.vGlob.length = S.vGlob.length
  pres_old : ∀ lv < S.vNext, S'.vGlob.getD lv 0 = S.vGlob.getD lv 0
  copied : ∀ i < St.vNext, S'.vGlob.getD (S.vNext + i) 0 = S.vGlob.getD (St.vGlob.getD i 0) 0

def sbdReplaceCopyVertsSpec (w : ℕ) :
    Spec (SBDLayout × SBDLayout × SBDState × SBDState) where
  pre := fun (L, Lt, S, St) args =>
    ⌜args = [L.descP, Lt.descP] ∧
      S.StructValid ∧ St.StructValid ∧
      S.vNext + St.vNext ≤ S.hg.capV ∧
      (∀ i < St.vNext, St.vGlob.getD i 0 < S.vNext) ∧
      1 < 2 ^ w ∧ L.AddrsOk S w ∧ Lt.AddrsOk St w⌝ *
    sbdAssn L S * sbdAssn Lt St
  post := fun (L, Lt, S, St) args r =>
    ⨆ (S1 : SBDState),
      ⌜args = [L.descP, Lt.descP] ∧ r = S.vNext ∧
        CopyVertsPost S St S1 ∧ S1.StructValid ∧ L.AddrsOk S1 w⌝ *
      sbdAssn L S1 * sbdAssn Lt St

theorem sbdReplaceCopyVerts_meets {w : ℕ} {p : Program} {f copyVertsP : ℕ}
    (hp : p.procs[f]? = some (sbdReplaceCopyVerts copyVertsP))
    (hCV : Meets w p copyVertsP ((sbdCopyVertsOffsetSpec w).withCost fun x _ => 50 * x.2.2.2 + 30)) :
    Meets w p f ((sbdReplaceCopyVertsSpec w).withCost fun x _ => 50 * x.2.2.2.vNext + 100) := by
  sep_enter ⟨L, Lt, S, St⟩ with hS hSt hvCap hlt h1W hAdS hAdSt
  sep_apply sbdAssn_unfold L S; sep_apply sbd_list_23_rep L
  sep_apply sbd_list_5_rep L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root
  sep_apply sbdArenaAssn_unfold_rep L S
  sep_apply sbdAssn_unfold Lt St; sep_apply sbd_list_23_rep Lt
  sep_apply sbd_list_5_rep Lt.hdrP St.nodeNext St.teNext St.adhNext St.vNext St.root
  sep_apply sbdArenaAssn_unfold_rep Lt St
  have h1 : S.vNext + St.vNext ≤ S.vGlob.length := by rw [hS.len_vGlob]; exact hvCap
  have h2 : St.vNext ≤ St.vGlob.length := by rw [hSt.len_vGlob]; exact hSt.vNext_le
  have h3 : L.vGlobP + S.vGlob.length < 2 ^ w := by rw [hS.len_vGlob]; exact hAdS.vGlobP
  have h4 : Lt.vGlobP + St.vGlob.length < 2 ^ w := by rw [hSt.len_vGlob]; exact hAdSt.vGlobP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (S.vGlob, St.vGlob, S.vNext, St.vNext)
  have hlen_vg : vgDst'.length = S.vGlob.length := by assumption
  have hpres_vg : ∀ lv < S.vNext, vgDst'.getD lv 0 = S.vGlob.getD lv 0 := by assumption
  have hcop_vg : ∀ i < St.vNext,
      vgDst'.getD (S.vNext + i) 0 = S.vGlob.getD (St.vGlob.getD i 0) 0 := by assumption
  sep_step
  wr_set S' : SBDState := { S with vNext := S.vNext + St.vNext, vGlob := vgDst' }
  have hS'V : S'.StructValid := by
    refine ⟨hS.len_nActive, hS.len_nIsLeaf, hS.len_nLeafEdge, hS.len_nDeg, hS.len_nSize,
      hS.len_nParEdge, hS.len_nEdgeHead, hS.len_teActive, hS.len_teAdhHead, hS.len_teAdhLen,
      hS.len_hNode, hS.len_hOpp, hS.len_hEdge, hS.len_hPrev, hS.len_hNext, hS.len_hTorsoE,
      hS.len_aVert, hS.len_aNext, hlen_vg.trans hS.len_vGlob, hS.len_eToH, hS.len_gMark,
      hS.nodeNext_le, hS.teNext_pos, hS.teNext_le, hS.adhNext_pos, hS.adhNext_le,
      hvCap, hS.hg_valid, hS.gMark_zero⟩
  have hAdS' : L.AddrsOk S' w := hAdS.of_same_caps rfl rfl rfl rfl rfl rfl rfl
  rw [show sbdNodeAssn L S = sbdNodeAssn L S' from rfl,
      show sbdEdgeAssn L S = sbdEdgeAssn L S' from rfl,
      show sbdAdhAssn L S = sbdAdhAssn L S' from rfl]
  sep_apply (sbdArenaAssn_unfold_rep L S').symm
  sep_apply (sbd_list_5_rep L.hdrP S'.nodeNext S'.teNext S'.adhNext S'.vNext S'.root).symm
  sep_apply (sbd_list_23_rep L).symm
  sep_apply (sbdAssn_unfold L S').symm
  sep_apply (sbdArenaAssn_unfold_rep Lt St).symm
  sep_apply (sbd_list_5_rep Lt.hdrP St.nodeNext St.teNext St.adhNext St.vNext St.root).symm
  sep_apply (sbd_list_23_rep Lt).symm
  sep_apply (sbdAssn_unfold Lt St).symm
  sep_run
  exact ⟨rfl, hlen_vg, hpres_vg, hcop_vg⟩

/-! ## Wrapper 2: `sbdReplaceCopyNodes` (`O(St.nodeNext + 1)`) -/

/-- Wrapper around `sbdCopyIntNodes` that reads array pointers and `nodeNext0, stNodeNext` from
the SBD descriptors, copies all active internal nodes of `St` into `S`, updates
`S.nodeNext := nodeNext1`, and returns `nodeNext0`. -/
wram_def sbdReplaceCopyNodes (copyIntNodesP : ℕ) (sbdDescP, stDescP, nodeMapP) {
  hdrP := mem[sbdDescP]
  nActDP := mem[sbdDescP + 2]
  nLeafDP := mem[sbdDescP + 3]
  nDegDP := mem[sbdDescP + 5]
  nSizeDP := mem[sbdDescP + 6]
  nParDP := mem[sbdDescP + 7]
  nHeadDP := mem[sbdDescP + 8]
  stHdrP := mem[stDescP]
  nActSP := mem[stDescP + 2]
  nLeafSP := mem[stDescP + 3]
  nDegSP := mem[stDescP + 5]
  nSizeSP := mem[stDescP + 6]
  nodeNext0 := mem[hdrP]
  stNodeNext := mem[stHdrP]
  nodeNext1 := copyIntNodesP(nActDP, nLeafDP, nDegDP, nSizeDP, nParDP, nHeadDP,
    nActSP, nLeafSP, nDegSP, nSizeSP, nodeMapP, nodeNext0, stNodeNext)
  mem[hdrP] := nodeNext1
  return nodeNext0
}

/-- Postcondition relation for `sbdReplaceCopyNodes`. -/
structure CopyNodesPost (S St S' : SBDState) (nodeMap0 nodeMap' : List ℕ) : Prop where
  structV : S'.StructValid
  eq_fields : S' = { S with
    nodeNext := S.nodeNext + countIntNodes St St.nodeNext,
    nActive := S'.nActive, nIsLeaf := S'.nIsLeaf, nDeg := S'.nDeg,
    nSize := S'.nSize, nParEdge := S'.nParEdge, nEdgeHead := S'.nEdgeHead }
  rel : CopyIntRel S St nodeMap0 St.nodeNext
    ⟨S'.nActive, S'.nIsLeaf, S'.nDeg, S'.nSize, S'.nParEdge, S'.nEdgeHead, nodeMap'⟩

def sbdReplaceCopyNodesSpec (w : ℕ) :
    Spec (SBDLayout × SBDLayout × SBDState × SBDState × List ℕ) where
  pre := fun (L, Lt, S, St, nodeMap0) args =>
    ⨆ (nmP : ℕ),
      ⌜args = [L.descP, Lt.descP, nmP] ∧
        S.StructValid ∧ St.StructValid ∧
        S.nodeNext + countIntNodes St St.nodeNext ≤ S.capN ∧
        St.nodeNext ≤ nodeMap0.length ∧
        1 < 2 ^ w ∧ L.AddrsOk S w ∧ Lt.AddrsOk St w ∧ nmP + nodeMap0.length < 2 ^ w⌝ *
      sbdAssn L S * sbdAssn Lt St * Assn.list nmP nodeMap0
  post := fun (L, Lt, S, St, nodeMap0) args r =>
    ⨆ (nmP : ℕ) (S2 : SBDState) (nodeMap' : List ℕ),
      ⌜args = [L.descP, Lt.descP, nmP] ∧ r = S.nodeNext ∧
        CopyNodesPost S St S2 nodeMap0 nodeMap' ∧ L.AddrsOk S2 w⌝ *
      sbdAssn L S2 * sbdAssn Lt St * Assn.list nmP nodeMap'

set_option maxHeartbeats 800000 in
theorem sbdReplaceCopyNodes_meets {w : ℕ} {p : Program} {f copyIntNodesP : ℕ}
    (hp : p.procs[f]? = some (sbdReplaceCopyNodes copyIntNodesP))
    (hCN : Meets w p copyIntNodesP ((sbdCopyIntNodesSpec w).withCost fun x _ => 110 * x.2.1.nodeNext + 35)) :
    Meets w p f ((sbdReplaceCopyNodesSpec w).withCost fun x _ => 110 * x.2.2.2.1.nodeNext + 140) := by
  sep_enter ⟨L, Lt, S, St, nodeMap0⟩ with hS hSt hcap hnmL h1W hAdS hAdSt hnmP
  sep_apply sbdAssn_unfold L S; sep_apply sbd_list_23_rep L
  sep_apply sbd_list_5_rep L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root
  sep_apply sbdNodeAssn_unfold L S
  sep_apply sbdAssn_unfold Lt St; sep_apply sbd_list_23_rep Lt
  sep_apply sbd_list_5_rep Lt.hdrP St.nodeNext St.teNext St.adhNext St.vNext St.root
  sep_apply sbdNodeAssn_unfold Lt St
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (copyIntDstAssn_unfold_rep L.nActiveP L.nIsLeafP L.nDegP L.nSizeP L.nParEdgeP L.nEdgeHeadP nmP
    S.nActive S.nIsLeaf S.nDeg S.nSize S.nParEdge S.nEdgeHead nodeMap0).symm
  sep_apply (copyIntSrcAssn_unfold_rep Lt.nActiveP Lt.nIsLeafP Lt.nDegP Lt.nSizeP St).symm
  have hA1 := hAdS.nActiveP; have hA2 := hAdS.nIsLeafP; have hA3 := hAdS.nDegP
  have hA4 := hAdS.nSizeP; have hA5 := hAdS.nParEdgeP; have hA6 := hAdS.nEdgeHeadP
  have hA7 := hAdSt.nActiveP; have hA8 := hAdSt.nIsLeafP; have hA9 := hAdSt.nDegP
  have hA10 := hAdSt.nSizeP
  sep_step from (S, St, nodeMap0)
  clear hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10
  have hRel : CopyIntRel S St nodeMap0 St.nodeNext U := by assumption
  sep_apply copyIntDstAssn_unfold_rep L.nActiveP L.nIsLeafP L.nDegP L.nSizeP L.nParEdgeP L.nEdgeHeadP nmP
    U.nAct U.nLeaf U.nDeg U.nSize U.nPar U.nHead U.nodeMap
  sep_apply copyIntSrcAssn_unfold_rep Lt.nActiveP Lt.nIsLeafP Lt.nDegP Lt.nSizeP St
  try subst nodeNext1
  sep_step
  wr_set S' : SBDState := { S with
    nodeNext := S.nodeNext + countIntNodes St St.nodeNext,
    nActive := U.nAct, nIsLeaf := U.nLeaf, nDeg := U.nDeg,
    nSize := U.nSize, nParEdge := U.nPar, nEdgeHead := U.nHead }
  have hS'V : S'.StructValid := by
    refine ⟨hRel.lens.1, hRel.lens.2.1, hS.len_nLeafEdge, hRel.lens.2.2.1,
      hRel.lens.2.2.2.1, hRel.lens.2.2.2.2.1, hRel.lens.2.2.2.2.2.1,
      hS.len_teActive, hS.len_teAdhHead, hS.len_teAdhLen,
      hS.len_hNode, hS.len_hOpp, hS.len_hEdge, hS.len_hPrev, hS.len_hNext, hS.len_hTorsoE,
      hS.len_aVert, hS.len_aNext, hS.len_vGlob, hS.len_eToH, hS.len_gMark,
      hcap, hS.teNext_pos, hS.teNext_le, hS.adhNext_pos, hS.adhNext_le,
      hS.vNext_le, hS.hg_valid, hS.gMark_zero⟩
  have hAdS' : L.AddrsOk S' w := hAdS.of_same_caps rfl rfl rfl rfl rfl rfl rfl
  rw [show sbdEdgeAssn L S = sbdEdgeAssn L S' from rfl,
      show sbdAdhAssn L S = sbdAdhAssn L S' from rfl,
      show sbdArenaAssn L S = sbdArenaAssn L S' from rfl]
  sep_apply (sbdNodeAssn_unfold L S').symm
  sep_apply (sbd_list_5_rep L.hdrP S'.nodeNext S'.teNext S'.adhNext S'.vNext S'.root).symm
  sep_apply (sbd_list_23_rep L).symm
  sep_apply (sbdAssn_unfold L S').symm
  sep_apply (sbdNodeAssn_unfold Lt St).symm
  sep_apply (sbd_list_5_rep Lt.hdrP St.nodeNext St.teNext St.adhNext St.vNext St.root).symm
  sep_apply (sbd_list_23_rep Lt).symm
  sep_apply (sbdAssn_unfold Lt St).symm
  sep_run
  exact ⟨hS'V, rfl, hRel⟩

/-! ## Wrapper 3: `sbdReplaceRecompPar` (`O(sumDegRange + 1)`) -/

/-- Wrapper around `sbdRecomputeSubtreePar` that reads `nodeNext1 = mem[mem[sbdDescP]]` from the
descriptor so `sbdReplaceNode` does not unfold `sbdAssn`. -/
wram_def sbdReplaceRecompPar (recompParP : ℕ) (sbdDescP, t, nodeNext0, qBufP) {
  hdrP := mem[sbdDescP]
  nodeNext1 := mem[hdrP]
  rNew := recompParP(sbdDescP, t, nodeNext0, nodeNext1, qBufP)
  return rNew
}

def sbdReplaceRecompParSpec (w : ℕ) : Spec RecompParIn where
  pre := fun I args =>
    ⨆ (qBufP : ℕ),
      ⌜args = [I.L.descP, I.t, I.nodeNext0, qBufP] ∧
        I.S.StructValid ∧ I.t < I.nodeNext0 ∧ I.nodeNext0 < I.S.nodeNext ∧
        I.S.nodeNext - I.nodeNext0 ≤ I.qBuf0.length ∧
        (I.S.root ≠ I.t →
          let pTe := I.S.nParEdge.getD I.t 0
          1 ≤ pTe ∧ pTe < I.S.teNext ∧
          (I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 → I.S.hNode.getD (2 * pTe) 0 < I.S.nodeNext) ∧
          (¬ I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 →
            I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe + 1) 0 ∧ I.S.hNode.getD (2 * pTe + 1) 0 < I.S.nodeNext)) ∧
        (∀ x, I.nodeNext0 ≤ x → x < I.S.nodeNext →
          I.S.nParEdge.getD x 0 = 0 ∧
          ValidDLL (I.S.nEdgeHead.getD x 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) (I.nodeSlots x) ∧
          (I.nodeSlots x).length = I.S.nDeg.getD x 0 ∧
          ∀ h ∈ I.nodeSlots x,
            1 ≤ I.S.hEdge.getD h 0 ∧ I.S.hEdge.getD h 0 < I.S.teNext ∧
            I.S.hOpp.getD h 0 < 2 * I.S.teNext ∧
            I.S.hNode.getD (I.S.hOpp.getD h 0) 0 < I.S.nodeNext) ∧
        1 < 2 ^ w ∧ I.L.AddrsOk I.S w ∧ qBufP + I.qBuf0.length < 2 ^ w⌝ *
      sbdAssn I.L I.S * Assn.list qBufP I.qBuf0
  post := fun I args r =>
    ⨆ (qBufP : ℕ) (S5 : SBDState) (qBuf' : List ℕ),
      ⌜args = [I.L.descP, I.t, I.nodeNext0, qBufP] ∧
        r = recompRoot I ∧ qBuf'.length = I.qBuf0.length ∧
        RecompParPost I S5 ∧ I.L.AddrsOk S5 w⌝ *
      sbdAssn I.L S5 * Assn.list qBufP qBuf'

theorem sbdReplaceRecompPar_meets {w : ℕ} {p : Program} {f recompParP : ℕ}
    (hp : p.procs[f]? = some (sbdReplaceRecompPar recompParP))
    (hRP : Meets w p recompParP ((sbdRecomputeSubtreeParSpec w).withCost fun I _ =>
      100 * sumDegRange I.S I.nodeNext0 I.S.nodeNext + 250)) :
    Meets w p f ((sbdReplaceRecompParSpec w).withCost fun I _ =>
      100 * sumDegRange I.S I.nodeNext0 I.S.nodeNext + 300) := by
  sep_enter I with hS ht_lt hnn_lt hqLen hparT hslots h1W hAdS hqP
  sep_apply sbdAssn_unfold I.L I.S; sep_apply sbd_list_23_rep I.L
  sep_apply sbd_list_5_rep I.L.hdrP I.S.nodeNext I.S.teNext I.S.adhNext I.S.vNext I.S.root
  sep_step; sep_step
  sep_apply (sbd_list_5_rep I.L.hdrP I.S.nodeNext I.S.teNext I.S.adhNext I.S.vNext I.S.root).symm
  sep_apply (sbd_list_23_rep I.L).symm
  sep_apply (sbdAssn_unfold I.L I.S).symm
  sep_step from I
  sep_run

end MinorDecomp
