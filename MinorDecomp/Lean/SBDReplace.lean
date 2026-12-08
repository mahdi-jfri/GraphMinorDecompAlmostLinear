module

public import MinorDecomp.Lean.SBDReplaceGlue
import MinorDecomp.Lean.SBDReplaceValid
import MinorDecomp.Wram.FastArithHook

/-!
# Node replacement in a stored superbranch decomposition (Korhonen, Lemma 8.5)

Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`): given an internal node `t` of a stored
superbranch decomposition `𝒯` of `G` and a superbranch decomposition `𝒯_t` of `torso(t)`, the
representation of `𝒯` can be turned into one of `𝒯 ◁ (t, 𝒯_t)` in time
`O(adhsize(𝒯_t) · ‖torso(t)‖)`.

The program `sbdReplaceNode` follows the proof of the lemma in five phases: copy the vertex map
of `𝒯_t` (`sbdReplaceCopyVerts`), copy its internal nodes (`sbdReplaceCopyNodes`), copy its
internal edges with their adhesions (`sbdCopyIntEdges`), attach each neighbour `u` of `t` to the
internal node of `𝒯_t` next to the leaf of `e_u` (`sbdRewireLeaves`), and recompute the parent
pointers of the new nodes (`sbdReplaceRecompPar`).

`sbdReplaceNode_meets` proves the program with the cost of the five phases written out.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`): `sbdReplaceNode` -/

/-- Replace active internal node `t` of `sbdDescP` by refinement store `stDescP`, using scratch
buffers `nodeMapP` and `qBufP`. Returns the new subtree root `rNew`. -/
wram_def sbdReplaceNode (copyVertsW copyNodesW copyIntEdgesP rewireLeavesP recompParW : ℕ)
    (sbdDescP, t, stDescP, nodeMapP, qBufP) {
  vOff := copyVertsW(sbdDescP, stDescP)
  nodeNext0 := copyNodesW(sbdDescP, stDescP, nodeMapP)
  x := copyIntEdgesP(sbdDescP, stDescP, nodeMapP, vOff)
  x := rewireLeavesP(sbdDescP, stDescP, nodeMapP, vOff)
  rNew := recompParW(sbdDescP, t, nodeNext0, qBufP)
  return rNew
}

/-- Input bundle for `sbdReplaceNodeSpec`. -/
structure ReplaceNodeIn where
  L : SBDLayout
  Lt : SBDLayout
  G : HGraph ℕ ℕ
  S : SBDState
  St : SBDState
  t : ℕ
  nodeMap0 : List ℕ
  qBuf0 : List ℕ

/-- Concrete 5-phase work expression for `sbdReplaceNode`. -/
def replaceNodeWork (S St : SBDState) : ℕ :=
  50 * St.vNext + 110 * St.nodeNext + 600 * sumIntEdgeAdh St St.teNext + 1050 * St.teNext +
  250 * sumLeafInc S St St.nodeNext + 550 * St.nodeNext +
  100 * (∑ x ∈ Finset.range St.nodeNext,
    if St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0 then St.nDeg.getD x 0 + 1 else 0) + 1000

/-- Word-RAM specification for **Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`)**. -/
def sbdReplaceNodeSpec (w : ℕ) : Spec ReplaceNodeIn where
  pre := fun I args =>
    ⨆ (nmP : ℕ) (qBufP : ℕ),
      let nI := countIntNodes I.St I.St.nodeNext
      let nE := countIntEdges I.St I.St.teNext
      let sA := sumIntEdgeAdh I.St I.St.teNext
      let nL := countLeaves I.St I.St.nodeNext
      let sDst := sumLeafDstInc I.St I.St.nodeNext
      ⌜args = [I.L.descP, I.t, I.Lt.descP, nmP, qBufP] ∧
        I.S.ValidAdh I.G ∧
        (∃ (ht_cap : I.t < I.S.capN) (ht_act : I.S.nActive.getD I.t 0 = 1),
          2 ≤ I.S.activeTree.degree ⟨I.t, ht_cap, ht_act⟩) ∧
        I.St.ValidAdh (I.S.torsoHGraph I.t) ∧
        (∀ i < I.St.vNext, I.St.vGlob.getD i 0 < I.S.vNext) ∧
        I.St.nodeNext ≤ I.nodeMap0.length ∧
        nI ≤ I.qBuf0.length ∧
        I.S.vNext + I.St.vNext ≤ I.S.hg.capV ∧
        I.S.nodeNext + nI ≤ I.S.capN ∧
        I.S.teNext + nE ≤ I.S.capTE ∧
        I.S.adhNext + sA ≤ I.S.capA ∧
        I.S.hg.edgeNext + 2 * nE + nL ≤ I.S.hg.capE ∧
        I.S.hg.incNext + 2 * sA + sDst ≤ I.S.hg.capI ∧
        I.S.hg.numEdges + 2 * nE + 1 < 2 ^ w ∧
        I.S.hg.totalInc + 2 * sA + sDst < 2 ^ w ∧
        (∀ lv < I.S.hg.capV, I.S.hg.vDeg.getD lv 0 + 2 * nE + nL + 1 < 2 ^ w) ∧
        2 * (I.S.teNext + nE) < 2 ^ w ∧
        sA + 1 < 2 ^ w ∧ sDst + 1 < 2 ^ w ∧ 1 < 2 ^ w ∧
        I.L.AddrsOk I.S w ∧ I.Lt.AddrsOk I.St w ∧
        nmP + I.nodeMap0.length < 2 ^ w ∧ qBufP + I.qBuf0.length < 2 ^ w⌝ *
      sbdAssn I.L I.S * sbdAssn I.Lt I.St *
      Assn.list nmP I.nodeMap0 * Assn.list qBufP I.qBuf0
  post := fun I args _r =>
    ⨆ (nmP : ℕ) (qBufP : ℕ) (S' : SBDState) (nodeMap' : List ℕ) (qBuf' : List ℕ),
      let nE := countIntEdges I.St I.St.teNext
      let sA := sumIntEdgeAdh I.St I.St.teNext
      let nL := countLeaves I.St I.St.nodeNext
      let sDst := sumLeafDstInc I.St I.St.nodeNext
      ⌜args = [I.L.descP, I.t, I.Lt.descP, nmP, qBufP] ∧
        nodeMap'.length = I.nodeMap0.length ∧ qBuf'.length = I.qBuf0.length ∧
        IsReplacedState I.S I.St S' I.t nodeMap' ∧
        S'.ValidAdh I.G ∧
        (∀ (hVA : I.S.ValidAdh I.G) (hVAt : I.St.ValidAdh (I.S.torsoHGraph I.t)) (hVA' : S'.ValidAdh I.G),
          hVA'.valid.toSBD.adhSize ≤ max hVA.valid.toSBD.adhSize hVAt.valid.toSBD.adhSize) ∧
        S'.hg.edgeNext = I.S.hg.edgeNext + 2 * nE + nL ∧
        S'.hg.incNext = I.S.hg.incNext + 2 * sA + sDst ∧
        S'.hg.numEdges = I.S.hg.numEdges + 2 * nE ∧
        S'.hg.totalInc ≤ I.S.hg.totalInc + 2 * sA + sDst ∧
        (∀ lv < I.S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ I.S.hg.vDeg.getD lv 0 + 2 * nE + nL) ∧
        I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * sbdAssn I.Lt I.St *
      Assn.list nmP nodeMap' * Assn.list qBufP qBuf'

set_option maxHeartbeats 800000 in
theorem sbdReplaceNode_meets {w : ℕ} {p : Program}
    {f copyVertsW copyNodesW copyIntEdgesP rewireLeavesP recompParW : ℕ}
    (hp : p.procs[f]? = some (sbdReplaceNode copyVertsW copyNodesW copyIntEdgesP rewireLeavesP recompParW))
    (hCV : Meets w p copyVertsW ((sbdReplaceCopyVertsSpec w).withCost fun x _ => 50 * x.2.2.2.vNext + 100))
    (hCN : Meets w p copyNodesW ((sbdReplaceCopyNodesSpec w).withCost fun x _ => 110 * x.2.2.2.1.nodeNext + 140))
    (hCE : Meets w p copyIntEdgesP ((sbdCopyIntEdgesSpec w).withCost fun I _ =>
      600 * sumIntEdgeAdh I.St I.St.teNext + 1050 * I.St.teNext + 120))
    (hRL : Meets w p rewireLeavesP ((sbdRewireLeavesSpec w).withCost fun I _ =>
      250 * sumLeafInc I.S0 I.St I.St.nodeNext + 550 * I.St.nodeNext + 100))
    (hRP : Meets w p recompParW ((sbdReplaceRecompParSpec w).withCost fun I _ =>
      100 * sumDegRange I.S I.nodeNext0 I.S.nodeNext + 300)) :
    Meets w p f ((sbdReplaceNodeSpec w).withCost fun I _ => replaceNodeWork I.S I.St) := by
  sep_enter I with hVA ht_ex hVAt hvg_lt hnmL hqL hvCap hnCap hteCap hadhCap heCap hiCap
    hnumW htotW hvDegW h2teW hsAW hsDW h1W hAdS hAdSt hnmP hqP
  obtain ⟨ht_cap, ht_act, ht_deg⟩ := ht_ex
  have hV := hVA.valid
  have hVt := hVAt.valid
  have hSV := hV.toStructValid
  have hStV := hVt.toStructValid
  have ht_lt : I.t < I.S.nodeNext := hV.active_lt I.t ht_cap ht_act
  have hintEx := exists_int_of_refinement hV ht_cap ht_act ht_deg hVt
  have hdll_t := hV.node_dll I.t ht_cap ht_act
  -- Phase 1: `vOff := copyVertsW(sbdDescP, stDescP)`
  sep_step from (I.L, I.Lt, I.S, I.St)
  have hP1 : CopyVertsPost I.S I.St S1 := by assumption
  have hS1V : S1.StructValid := by assumption
  have hAdS1 : I.L.AddrsOk S1 w := by assumption
  try subst vOff
  have hS1_eq := hP1.eq_fields
  -- Phase 2: `nodeNext0 := copyNodesW(sbdDescP, stDescP, nodeMapP)`
  have p2a : S1.nodeNext + countIntNodes I.St I.St.nodeNext ≤ S1.capN := by
    rw [hS1_eq]; exact hnCap
  sep_step from (I.L, I.Lt, S1, I.St, I.nodeMap0)
  clear p2a
  have hP2 : CopyNodesPost S1 I.St S2 I.nodeMap0 nodeMap' := by assumption
  have hAdS2 : I.L.AddrsOk S2 w := by assumption
  have hS2_eq := hP2.eq_fields
  have hS1_nn : S1.nodeNext = I.S.nodeNext := by rw [hS1_eq]
  have hS1_te : S1.teNext = I.S.teNext := by rw [hS1_eq]
  have hS1_adh : S1.adhNext = I.S.adhNext := by rw [hS1_eq]
  have hS1_capN : S1.capN = I.S.capN := by rw [hS1_eq]
  have hS1_capTE : S1.capTE = I.S.capTE := by rw [hS1_eq]
  have hS1_capA : S1.capA = I.S.capA := by rw [hS1_eq]
  have hS1_hg : S1.hg = I.S.hg := by rw [hS1_eq]
  have hS2_nn : S2.nodeNext = I.S.nodeNext + countIntNodes I.St I.St.nodeNext := by rw [hS2_eq, hS1_nn]
  have hS2_te : S2.teNext = I.S.teNext := by rw [hS2_eq, hS1_te]
  have hS2_adh : S2.adhNext = I.S.adhNext := by rw [hS2_eq, hS1_adh]
  have hS2_capN : S2.capN = I.S.capN := by rw [hS2_eq, hS1_capN]
  have hS2_capTE : S2.capTE = I.S.capTE := by rw [hS2_eq, hS1_capTE]
  have hS2_capA : S2.capA = I.S.capA := by rw [hS2_eq, hS1_capA]
  have hS2_hg : S2.hg = I.S.hg := by rw [hS2_eq, hS1_hg]
  have hS2_e2H : S2.eToH = I.S.eToH := by rw [hS2_eq, hS1_eq]
  have hS1_hN : S1.hNode = I.S.hNode := by rw [hS1_eq]
  have hS1_hO : S1.hOpp = I.S.hOpp := by rw [hS1_eq]
  have hS1_hE : S1.hEdge = I.S.hEdge := by rw [hS1_eq]
  have hS2_hN : S2.hNode = I.S.hNode := by rw [hS2_eq, hS1_hN]
  have hS2_hO : S2.hOpp = I.S.hOpp := by rw [hS2_eq, hS1_hO]
  have hS2_hE : S2.hEdge = I.S.hEdge := by rw [hS2_eq, hS1_hE]
  have hnm'_len : nodeMap'.length = I.nodeMap0.length := hP2.rel.lens.2.2.2.2.2.2
  have hnm_ok : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      nodeMap'.getD x 0 < S2.capN ∧ S2.nEdgeHead.getD (nodeMap'.getD x 0) 0 = 0 := by
    intro x hx hA hL
    have hc := hP2.rel.copied x hx hA hL; rw [hS1_nn] at hc
    have hlt := countIntNodes_lt_of_int I.St hx ⟨hA, hL⟩
    exact ⟨by rw [hc.1, hS2_capN]; wr_omega, by rw [hc.1]; exact hc.2.2.2.2.2.2⟩
  have hnm_inj : ∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
      I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
      I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
      nodeMap'.getD x₁ 0 = nodeMap'.getD x₂ 0 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hA₁ hL₁ hA₂ hL₂ heq
    have hc1 := (hP2.rel.copied x₁ hx₁ hA₁ hL₁).1
    have hc2 := (hP2.rel.copied x₂ hx₂ hA₂ hL₂).1
    dsimp only at hc1 hc2
    exact countIntNodes_inj hA₁ hL₁ hA₂ hL₂ (by wr_omega)
  -- Phase 3: `x := copyIntEdgesP(sbdDescP, stDescP, nodeMapP, vOff)`
  have p3a : I.St.nodeNext ≤ nodeMap'.length := by rw [hnm'_len]; exact hnmL
  have p3b : ∀ te < I.St.teNext, isIntTE I.St te →
      (∀ s ∈ I.St.teAdhSlots te, I.St.aVert.getD s 0 < S2.hg.capV) ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * te) 0), I.S.vNext + lv < S2.hg.capV) ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * te + 1) 0),
        I.S.vNext + lv < S2.hg.capV) := by
    intro te hte hint
    have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
    have hdll0 := hVt.node_dll _ (lt_of_lt_of_le hv.1 hVt.nodeNext_le) hv.2.1
    have hdll1 := hVt.node_dll _ (lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le) hv.2.2.2.1
    have hm0 : 2 * te ∈ I.St.nodeHalfEdges (I.St.hNode.getD (2 * te) 0) :=
      (hdll0.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.1.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩,
        Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, rfl⟩
    have hm1 : 2 * te + 1 ∈ I.St.nodeHalfEdges (I.St.hNode.getD (2 * te + 1) 0) :=
      (hdll1.2.2.1 _).mpr ⟨⟨hv.2.2.2.2.2.2.2.2.symm ▸ ⟨hint.1, hint.2.1, hint.2.2.1⟩,
        Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, rfl⟩
    have hd0 := hVt.deg_ge2_of_isLeaf_zero ⟨_, lt_of_lt_of_le hv.1 hVt.nodeNext_le, hv.2.1⟩ hint.2.2.2.1
    have hd1 := hVt.deg_ge2_of_isLeaf_zero ⟨_, lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le, hv.2.2.2.1⟩ hint.2.2.2.2
    have ha0 := (hVt.arena_edge_of_half _ hd0 (2 * te) hm0).1
    have ha1 := (hVt.arena_edge_of_half _ hd1 (2 * te + 1) hm1).1
    refine ⟨fun s hs => ?_, fun lv hlv => ?_, fun lv hlv => ?_⟩
    · have hmem : I.St.aVert.getD s 0 ∈ ((I.St.teAdhSlots te).map (fun a => I.St.aVert.getD a 0)).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [hVAt.adh_eq te ⟨hint.1, hint.2.1, hint.2.2.1⟩] at hmem
      have hvt_m : I.St.aVert.getD s 0 ∈ I.S.torsoVertSet I.t := by
        rw [← SBDState.torsoHGraph_verts]
        obtain ⟨e, _, heG, hve⟩ := (HGraph.mem_bd.mp hmem).1
        exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
      obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hvt_m
      obtain ⟨h1, hh1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      rw [hS2_hg]
      exact lt_of_lt_of_le (hV.arena_verts_lt _
        (hV.arena_edge_of_half ⟨I.t, ht_cap, ht_act⟩ ht_deg h1 hh1).1 _ hve).1 hV.vNext_le
    · rw [hS2_hg]; have := (hVt.arena_verts_lt _ ha0 lv hlv).1; wr_omega
    · rw [hS2_hg]; have := (hVt.arena_verts_lt _ ha1 lv hlv).1; wr_omega
  have p3c : S2.teNext + countIntEdges I.St I.St.teNext ≤ S2.capTE := by
    rw [hS2_te, hS2_capTE]; exact hteCap
  have p3d : S2.adhNext + sumIntEdgeAdh I.St I.St.teNext ≤ S2.capA := by
    rw [hS2_adh, hS2_capA]; exact hadhCap
  have p3e : S2.hg.edgeNext + 2 * countIntEdges I.St I.St.teNext ≤ S2.hg.capE := by
    rw [hS2_hg]; wr_omega
  have p3f : S2.hg.incNext + 2 * sumIntEdgeAdh I.St I.St.teNext ≤ S2.hg.capI := by
    rw [hS2_hg]; wr_omega
  have p3g : S2.hg.numEdges + 2 * countIntEdges I.St I.St.teNext < 2 ^ w := by
    rw [hS2_hg]; wr_omega
  have p3h : S2.hg.totalInc + 2 * sumIntEdgeAdh I.St I.St.teNext < 2 ^ w := by
    rw [hS2_hg]; wr_omega
  have p3i : ∀ lv < S2.hg.capV, S2.hg.vDeg.getD lv 0 + 2 * countIntEdges I.St I.St.teNext < 2 ^ w := by
    intro lv hlv; rw [hS2_hg] at hlv ⊢; have := hvDegW lv hlv; wr_omega
  have p3j : 2 * (S2.teNext + countIntEdges I.St I.St.teNext) < 2 ^ w := by
    rw [hS2_te]; exact h2teW
  have p3k : nmP + nodeMap'.length < 2 ^ w := by rw [hnm'_len]; exact hnmP
  have p3l : S2.StructValid := hP2.structV
  let I3 : CopyIntEdgesIn := ⟨I.L, I.Lt, S2, I.St, I.S.torsoHGraph I.t, nodeMap', I.S.vNext⟩
  sep_step from I3
  clear p3a p3b p3c p3d p3e p3f p3g p3h p3i p3j p3k p3l
  have hP3 : CopyIntEdgesRel I3 I.St.teNext S' := by assumption
  have hAdS3 : I.L.AddrsOk S' w := by assumption
  wr_set S3 := S'
  classical
  let initSlots : ℕ → List ℕ := fun x =>
    if h : x < I.St.nodeNext ∧ I.St.nActive.getD x 0 = 1 ∧ I.St.nIsLeaf.getD x 0 = 0 then
      (hP3.new_dll x h.1 h.2.1 h.2.2).choose
    else []
  have hinit_dll : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      ValidDLL (S3.nEdgeHead.getD (nodeMap'.getD x 0) 0) S3.hPrev S3.hNext (2 * S3.teNext) (initSlots x) := by
    intro x hx hA hL
    have hc := (hP3.new_dll x hx hA hL).choose_spec.1
    dsimp only [initSlots]; rw [dite_eq_left ⟨hx, hA, hL⟩]; exact hc
  have hinit_iff : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      ∀ h, h ∈ initSlots x ↔ ∃ te < I.St.teNext, isIntTE I.St te ∧
        ((I.St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (I.S.teNext + countIntEdges I.St te)) ∨
         (I.St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (I.S.teNext + countIntEdges I.St te) + 1)) := by
    intro x hx hA hL h
    dsimp only [initSlots]
    rw [dite_eq_left ⟨hx, hA, hL⟩, (hP3.new_dll x hx hA hL).choose_spec.2.2 h]
    dsimp only [I3]; rw [hS2_te]
  have hleaf_to_hU : ∀ l < I.St.nodeNext, isLeafNode I.St l →
      let eU := I.St.nLeafEdge.getD l 0
      let hU := I.S.eToH.getD eU 0
      eU ∈ I.S.torsoEdgeSet I.t ∧ hU ∈ I.S.nodeHalfEdges I.t ∧ I.S.hTorsoE.getD hU 0 = eU ∧
      eU ∈ I.S.hg.toHGraph.edges := by
    intro l hl0 hlf
    have hl_cap : l < I.St.capN := lt_of_lt_of_le hl0 hVt.nodeNext_le
    have hld := (hVt.leaf_flag ⟨l, hl_cap, hlf.2.1⟩).1.mp hlf.2.2
    have he_mem : I.St.nLeafEdge.getD l 0 ∈ I.S.torsoEdgeSet I.t := hVt.leaf_mem ⟨l, hl_cap, hlf.2.1⟩ hld
    obtain ⟨h1, hh1, hh1e⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
    have ha1 := hV.arena_edge_of_half ⟨I.t, ht_cap, ht_act⟩ ht_deg h1 hh1
    refine ⟨he_mem, ?_, ?_, ?_⟩
    · rw [← hh1e, ha1.2.1]; exact hh1
    · rw [← hh1e, ha1.2.1]
    · rw [← hh1e]; exact ha1.1
  have p4a : I.St.nodeNext ≤ nodeMap'.length := by rw [hnm'_len]; exact hnmL
  have p4b : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      nodeMap'.getD x 0 < S3.capN ∧
      ValidDLL (S3.nEdgeHead.getD (nodeMap'.getD x 0) 0) S3.hPrev S3.hNext
        (2 * S3.teNext) (initSlots x) := by
    intro x hx hA hL
    exact ⟨by rw [hP3.caps.1]; exact (hnm_ok x hx hA hL).1, hinit_dll x hx hA hL⟩
  have p4c : ∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
      I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
      I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
      x₁ ≠ x₂ → ∀ h, h ∈ initSlots x₁ → h ∉ initSlots x₂ := by
    intro x₁ hx₁ x₂ hx₂ hA₁ hL₁ hA₂ hL₂ hne h hm1 hm2
    obtain ⟨te₁, _, hi₁, hd₁⟩ := (hinit_iff x₁ hx₁ hA₁ hL₁ h).mp hm1
    obtain ⟨te₂, _, hi₂, hd₂⟩ := (hinit_iff x₂ hx₂ hA₂ hL₂ h).mp hm2
    have hce : countIntEdges I.St te₁ = countIntEdges I.St te₂ := by
      rcases hd₁ with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hd₂ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
    have hte_eq : te₁ = te₂ := by
      rcases lt_trichotomy te₁ te₂ with hlt | hEq | hgt
      · have := countIntEdges_lt I.St hlt hi₁; wr_omega
      · exact hEq
      · have := countIntEdges_lt I.St hgt hi₂; wr_omega
    subst hte_eq
    rcases hd₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hd₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact hne (a1.symm.trans a2)
    · wr_omega
    · wr_omega
    · exact hne (a1.symm.trans a2)
  have p4d : ∀ l < I.St.nodeNext, isLeafNode I.St l →
      let eU := I.St.nLeafEdge.getD l 0
      let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0
      let heV := I.St.hTorsoE.getD hV 0
      let hU := S3.eToH.getD eU 0
      eU ∈ S3.hg.toHGraph.edges ∧ 1 ≤ hU ∧ hU < 2 * S3.teNext ∧
      (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
        hU ∉ initSlots x) ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc heV, I.S.vNext + lv < S3.hg.capV) := by
    intro l hl hlf
    have hu := hleaf_to_hU l hl hlf
    have hp3 := hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu.2.2.2).1)
    have hhU_eq : S3.eToH.getD (I.St.nLeafEdge.getD l 0) 0 = I.S.eToH.getD (I.St.nLeafEdge.getD l 0) 0 :=
      hp3.2.2.trans (by rw [hS2_e2H])
    have hbd := hdll_t.1.bounds _ hu.2.1
    have hlopp := leaf_opp_internal hVt hintEx hlf
    dsimp only; rw [hhU_eq]
    refine ⟨hp3.1.mpr (hS2_hg.symm ▸ hu.2.2.2), hbd.1, by rw [hP3.hdr.2.1, hS2_te]; wr_omega, fun x hx hA hL hm => ?_, fun lv hlv => ?_⟩
    · obtain ⟨te, _, _, hor⟩ := (hinit_iff x hx hA hL _).mp hm
      rcases hor with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> wr_omega
    · rw [hP3.caps.2.2.2.2.1, hS2_hg]
      have := (hVt.arena_verts_lt _ hlopp.2.2.2.2.2.2.2.2.2.2.2.1 lv hlv).1; wr_omega
  have p4e : ∀ l₁ < I.St.nodeNext, ∀ l₂ < I.St.nodeNext,
      isLeafNode I.St l₁ → isLeafNode I.St l₂ → l₁ ≠ l₂ →
      I.St.nLeafEdge.getD l₁ 0 ≠ I.St.nLeafEdge.getD l₂ 0 ∧
      S3.eToH.getD (I.St.nLeafEdge.getD l₁ 0) 0 ≠ S3.eToH.getD (I.St.nLeafEdge.getD l₂ 0) 0 := by
    intro l₁ hl₁ l₂ hl₂ hlf₁ hlf₂ hne
    have hu1 := hleaf_to_hU l₁ hl₁ hlf₁; have hu2 := hleaf_to_hU l₂ hl₂ hlf₂
    have hd1 := (hVt.leaf_flag ⟨l₁, lt_of_lt_of_le hl₁ hVt.nodeNext_le, hlf₁.2.1⟩).1.mp hlf₁.2.2
    have hd2 := (hVt.leaf_flag ⟨l₂, lt_of_lt_of_le hl₂ hVt.nodeNext_le, hlf₂.2.1⟩).1.mp hlf₂.2.2
    have hne_e : I.St.nLeafEdge.getD l₁ 0 ≠ I.St.nLeafEdge.getD l₂ 0 := fun h =>
      hne (congrArg Subtype.val (hVt.leaf_inj _ _ hd1 hd2 h))
    have h1 := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu1.2.2.2).1)).2.2.trans (by rw [hS2_e2H])
    have h2 := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu2.2.2.2).1)).2.2.trans (by rw [hS2_e2H])
    refine ⟨hne_e, fun heq => hne_e ?_⟩
    rw [h1, h2] at heq; rw [← hu1.2.2.1, heq, hu2.2.2.1]
  have p4f : S3.hg.edgeNext + countLeaves I.St I.St.nodeNext ≤ S3.hg.capE := by
    rw [hP3.hg_cnt.1, hP3.caps.2.2.2.2.2.1, hS2_hg]; wr_omega
  have p4g : S3.hg.incNext + sumLeafDstInc I.St I.St.nodeNext ≤ S3.hg.capI := by
    rw [hP3.hg_cnt.2.1, hP3.caps.2.2.2.2.2.2, hS2_hg]; wr_omega
  have p4h : S3.hg.numEdges + 1 < 2 ^ w := by rw [hP3.hg_cnt.2.2.1, hS2_hg]; wr_omega
  have p4i : S3.hg.totalInc + sumLeafDstInc I.St I.St.nodeNext < 2 ^ w := by
    rw [hP3.hg_cnt.2.2.2.1, hS2_hg]; wr_omega
  have p4j : ∀ lv < S3.hg.capV,
      S3.hg.vDeg.getD lv 0 + countLeaves I.St I.St.nodeNext + 1 < 2 ^ w := by
    intro lv hlv; rw [hP3.caps.2.2.2.2.1, hS2_hg] at hlv
    have h3v := hP3.hg_cnt.2.2.2.2 lv (by rw [hS2_hg]; exact hlv)
    rw [hS2_hg] at h3v; dsimp only [I3] at h3v; have := hvDegW lv hlv; wr_omega
  have p4k : nmP + nodeMap'.length < 2 ^ w := by rw [hnm'_len]; exact hnmP
  have p4l : S3.StructValid := hP3.structV
  -- Phase 4: `x := rewireLeavesP(sbdDescP, stDescP, nodeMapP, vOff)`
  let I4 : RewireLeavesIn := ⟨I.L, I.Lt, S3, I.St, I.S.torsoHGraph I.t, nodeMap', I.S.vNext, initSlots⟩
  sep_step from I4
  clear p4a p4b p4c p4d p4e p4f p4g p4h p4i p4j p4k p4l
  have hP4 : RewireLeavesRel I4 I.St.nodeNext S'_1 := by assumption
  have hAdS4 : I.L.AddrsOk S'_1 w := by assumption
  wr_set S4 := S'_1
  have hS4_nn : S4.nodeNext = I.S.nodeNext + countIntNodes I.St I.St.nodeNext :=
    hP4.hdr.1.trans (hP3.hdr.1.trans hS2_nn)
  have hS4_te : S4.teNext = I.S.teNext + countIntEdges I.St I.St.teNext :=
    hP4.hdr.2.1.trans (hP3.hdr.2.1.trans (by rw [hS2_te]))
  have hS4_rt : S4.root = I.S.root := hP4.hdr.2.2.2.2.trans (hP3.hdr.2.2.2.2.trans (by dsimp only [I3]; rw [hS2_eq, hS1_eq]))
  have hS4_nPar_old : ∀ y < I.S.nodeNext, S4.nParEdge.getD y 0 = I.S.nParEdge.getD y 0 := fun y hy => by
    rw [hP4.unchanged.2.2.2.2.2.1, hP3.nodes_pres.2.2.2.2.2.1]
    exact (hP2.rel.pres_old y (hS1_nn.symm ▸ hy)).2.2.2.2.1.trans (by rw [hS1_eq])
  let nodeSlots : ℕ → List ℕ := fun z =>
    if h : I.S.nodeNext ≤ z ∧ z < S4.nodeNext then
      let ex := exists_int_of_countIntNodes I.St I.St.nodeNext (z - I.S.nodeNext) (by wr_omega)
      (hP4.dll_new ex.choose ex.choose_spec.1 ex.choose_spec.2.1 ex.choose_spec.2.2.1).choose
    else []
  have hnslots_ok : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      ValidDLL (S4.nEdgeHead.getD (nodeMap'.getD x 0) 0) S4.hPrev S4.hNext (2 * S4.teNext)
        (nodeSlots (nodeMap'.getD x 0)) ∧
      (∀ h, h ∈ nodeSlots (nodeMap'.getD x 0) ↔
        (∃ te < I.St.teNext, isIntTE I.St te ∧
          ((I.St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (I.S.teNext + countIntEdges I.St te)) ∨
           (I.St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (I.S.teNext + countIntEdges I.St te) + 1))) ∨
        (∃ l < I.St.nodeNext, isLeafNode I.St l ∧
          I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD l 0) 0) 0 = x ∧
          h = I.S.eToH.getD (I.St.nLeafEdge.getD l 0) 0)) := by
    intro x hx hA hL
    have hc := (hP2.rel.copied x hx hA hL).1; dsimp only at hc; rw [hS1_nn] at hc
    have hlt := countIntNodes_lt_of_int I.St hx ⟨hA, hL⟩
    have hrng : I.S.nodeNext ≤ nodeMap'.getD x 0 ∧ nodeMap'.getD x 0 < S4.nodeNext := by wr_omega
    dsimp only [nodeSlots]; rw [dite_eq_left hrng]
    wr_set ex := exists_int_of_countIntNodes I.St I.St.nodeNext (nodeMap'.getD x 0 - I.S.nodeNext) (by wr_omega)
    have hx_eq : ex.choose = x := countIntNodes_inj ex.choose_spec.2.1 ex.choose_spec.2.2.1 hA hL (by
      have := ex.choose_spec.2.2.2; wr_omega)
    have hspec := (hP4.dll_new ex.choose ex.choose_spec.1 ex.choose_spec.2.1 ex.choose_spec.2.2.1).choose_spec
    refine ⟨?_, fun h => ?_⟩
    · have e : S4.nEdgeHead.getD (I4.nodeMap.getD ex.choose 0) 0 =
          S4.nEdgeHead.getD (nodeMap'.getD x 0) 0 := by dsimp only [I4]; rw [hx_eq]
      exact (congrArg (fun z => ValidDLL z S4.hPrev S4.hNext (2 * S4.teNext) _) e).mp hspec.1
    rw [hspec.2 h, hx_eq, hinit_iff x hx hA hL h]
    refine or_congr Iff.rfl ⟨?_, ?_⟩ <;> (rintro ⟨l, hl, hlf, hxv, rfl⟩; refine ⟨l, hl, hlf, hxv, ?_⟩)
    · exact (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp (hleaf_to_hU l hl hlf).2.2.2).1)).2.2.trans (by rw [hS2_e2H])
    · exact ((hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp (hleaf_to_hU l hl hlf).2.2.2).1)).2.2.trans (by rw [hS2_e2H])).symm
  have p5a : I.S.nodeNext < S4.nodeNext := by
    obtain ⟨x0, hx0, ha0, hl0⟩ := hintEx
    have := countIntNodes_lt_of_int I.St hx0 ⟨ha0, hl0⟩; wr_omega
  have p5b : S4.nodeNext - I.S.nodeNext ≤ I.qBuf0.length := by wr_omega
  have p5c : S4.root ≠ I.t →
      let pTe := S4.nParEdge.getD I.t 0
      1 ≤ pTe ∧ pTe < S4.teNext ∧
      (I.S.nodeNext ≤ S4.hNode.getD (2 * pTe) 0 → S4.hNode.getD (2 * pTe) 0 < S4.nodeNext) ∧
      (¬ I.S.nodeNext ≤ S4.hNode.getD (2 * pTe) 0 →
        I.S.nodeNext ≤ S4.hNode.getD (2 * pTe + 1) 0 ∧
          S4.hNode.getD (2 * pTe + 1) 0 < S4.nodeNext) := by
    intro hrt_ne
    rw [hS4_rt] at hrt_ne
    rw [hS4_nPar_old I.t ht_lt]
    have hparT := hV.par_nonroot ⟨I.t, ht_cap, ht_act⟩ (Ne.symm hrt_ne)
    obtain ⟨hpte, pT, _, hep_tp, _⟩ := hparT
    wr_set pTe := I.S.nParEdge.getD I.t 0
    have hvS := hV.te_valid pTe hpte
    have hrew_end : ∀ h, h ∈ I.S.nodeHalfEdges I.t →
        I.S.nodeNext ≤ S4.hNode.getD h 0 ∧ S4.hNode.getD h 0 < S4.nodeNext := by
      intro h hh
      have he_mem : I.S.hTorsoE.getD h 0 ∈ (I.S.torsoHGraph I.t).edges :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
      obtain ⟨l, hld, hle⟩ := hVt.leaf_surj _ he_mem
      have hlf : isLeafNode I.St l.1 := ⟨hVt.active_lt _ l.2.1 l.2.2, l.2.2, (hVt.leaf_flag l).1.mpr hld⟩
      have hlopp := leaf_opp_internal hVt hintEx hlf
      have hrw := hP4.rewired_leaf l.1 hlf.1 hlf
      have ha_t := hV.arena_edge_of_half ⟨I.t, ht_cap, ht_act⟩ ht_deg h hh
      have h3e := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp ha_t.1).1)).2.2.trans (by rw [hS2_e2H])
      have hh_eq : S3.eToH.getD (I.St.nLeafEdge.getD l.1 0) 0 = h := by
        rw [hle, h3e, ha_t.2.1]
      have hhn : S4.hNode.getD h 0 = nodeMap'.getD (I.St.hNode.getD (I.St.hOpp.getD (I.St.nEdgeHead.getD l.1 0) 0) 0) 0 := by
        have := hrw.2.2.2.2; rwa [hh_eq] at this
      have hc := (hP2.rel.copied _ hlopp.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.1 hlopp.2.2.2.2.2.2.2.2.2.2.1).1
      have hlt := countIntNodes_lt_of_int I.St hlopp.2.2.2.2.2.2.2.2.1
        ⟨hlopp.2.2.2.2.2.2.2.2.2.1, hlopp.2.2.2.2.2.2.2.2.2.2.1⟩
      rw [hhn, hc, hS1_nn]; wr_omega
    have hpres_end : ∀ h < 2 * I.S.teNext, h ∉ I.S.nodeHalfEdges I.t →
        S4.hNode.getD h 0 = I.S.hNode.getD h 0 := by
      intro h hh hnot
      have hno3 : ∀ l < I.St.nodeNext, isLeafNode I.St l → S3.eToH.getD (I.St.nLeafEdge.getD l 0) 0 ≠ h := by
        intro l hl hlf heq
        have hu := hleaf_to_hU l hl hlf
        have h3e := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu.2.2.2).1)).2.2.trans (by rw [hS2_e2H])
        rw [h3e] at heq; exact hnot (heq ▸ hu.2.1)
      have hp4 := (hP4.other_half_pres h hno3).2
      have hp3 := hP3.old_te_pres (h / 2) (by rw [hS2_te]; wr_omega)
      have hpar : h = 2 * (h / 2) ∨ h = 2 * (h / 2) + 1 := by wr_omega
      rw [hp4]; rcases hpar with c | c <;> rw [c]
      · exact hp3.2.2.2.1.trans (by dsimp only [I3]; rw [hS2_hN])
      · exact hp3.2.2.2.2.1.trans (by dsimp only [I3]; rw [hS2_hN])
    refine ⟨hpte.1, by have := hpte.2.1; wr_omega, ?_, ?_⟩
    · intro hge
      rcases hep_tp with ⟨h0, _⟩ | ⟨h0, h1⟩
      · have hm0 : 2 * pTe ∈ I.S.nodeHalfEdges I.t := (hdll_t.2.2.1 _).mpr
          ⟨⟨hvS.2.2.2.2.2.2.2.1.symm ▸ hpte, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, h0⟩
        exact (hrew_end _ hm0).2
      · have hnt0 : 2 * pTe ∉ I.S.nodeHalfEdges I.t := fun hm =>
          hvS.2.2.2.2.1 (((hdll_t.2.2.1 _).mp hm).2.trans h1.symm)
        rw [hpres_end (2 * pTe) (by have := hpte.2.1; wr_omega) hnt0] at hge
        have := hvS.1; wr_omega
    · intro hnotge
      rcases hep_tp with ⟨h0, _⟩ | ⟨_, h1⟩
      · have hm0 : 2 * pTe ∈ I.S.nodeHalfEdges I.t := (hdll_t.2.2.1 _).mpr
          ⟨⟨hvS.2.2.2.2.2.2.2.1.symm ▸ hpte, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, h0⟩
        exact (hnotge (hrew_end _ hm0).1).elim
      · have hm1 : 2 * pTe + 1 ∈ I.S.nodeHalfEdges I.t := (hdll_t.2.2.1 _).mpr
          ⟨⟨hvS.2.2.2.2.2.2.2.2.symm ▸ hpte, Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, h1⟩
        exact hrew_end _ hm1
  have p5d : ∀ x, I.S.nodeNext ≤ x → x < S4.nodeNext →
      S4.nParEdge.getD x 0 = 0 ∧
      ValidDLL (S4.nEdgeHead.getD x 0) S4.hPrev S4.hNext (2 * S4.teNext) (nodeSlots x) ∧
      (nodeSlots x).length = S4.nDeg.getD x 0 ∧
      ∀ h ∈ nodeSlots x,
        1 ≤ S4.hEdge.getD h 0 ∧ S4.hEdge.getD h 0 < S4.teNext ∧
        S4.hOpp.getD h 0 < 2 * S4.teNext ∧
        S4.hNode.getD (S4.hOpp.getD h 0) 0 < S4.nodeNext := by
    intro z hz1 hz2
    obtain ⟨x, hx, ha, hl, hcx⟩ := exists_int_of_countIntNodes I.St I.St.nodeNext (z - I.S.nodeNext) (by wr_omega)
    have hc := hP2.rel.copied x hx ha hl; dsimp only at hc; rw [hS1_nn] at hc
    have hzeq : z = nodeMap'.getD x 0 := by wr_omega
    rw [hzeq]
    have hns := hnslots_ok x hx ha hl
    have hdeg_z : S4.nDeg.getD (nodeMap'.getD x 0) 0 = I.St.nDeg.getD x 0 := by
      rw [hP4.unchanged.2.2.1, hP3.nodes_pres.2.2.2.1, hc.1]; exact hc.2.2.2.1
    refine ⟨by rw [hP4.unchanged.2.2.2.2.2.1, hP3.nodes_pres.2.2.2.2.2.1, hc.1]; exact hc.2.2.2.2.2.1,
      hns.1,
      by rw [hdeg_z]; exact new_dll_length_eq_nDeg hV ht_cap ht_act ht_deg hVt hx ha hl hns.1.nodup hns.2,
      fun h hh => ?_⟩
    rcases (hns.2 h).mp hh with ⟨te, hte, hint, hdir⟩ | ⟨l, hl0, hlf, _, rfl⟩
    · have hct := hP3.copied_te te hte hint; dsimp only at hct; rw [hS2_te] at hct
      have hv := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
      have hce_lt := countIntEdges_lt I.St hte hint
      have hno_h : ∀ h', 2 * I.S.teNext ≤ h' →
          ∀ l < I.St.nodeNext, isLeafNode I.St l → S3.eToH.getD (I.St.nLeafEdge.getD l 0) 0 ≠ h' := by
        intro h' hh' l hl0 hlf heq
        have hu := hleaf_to_hU l hl0 hlf
        have h3e := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu.2.2.2).1)).2.2.trans (by rw [hS2_e2H])
        have hbd := (hdll_t.1.bounds _ hu.2.1).2
        rw [h3e] at heq; wr_omega
      rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hp1 := (hP4.other_half_pres _
          (hno_h (2 * (I.S.teNext + countIntEdges I.St te) + 1) (by wr_omega))).2
        have hhc := (hP2.rel.copied _ hv.2.2.1 hv.2.2.2.1 hint.2.2.2.2).1
        have hlt1 := countIntNodes_lt_of_int I.St hv.2.2.1 ⟨hv.2.2.2.1, hint.2.2.2.2⟩
        rw [hP4.unchanged.2.2.2.2.2.2.2.2.2.2.1, hP4.unchanged.2.2.2.2.2.2.2.2.2.1,
          hct.2.2.2.2.2.1, hct.2.2.2.1, hp1, hct.2.2.1, hhc, hS1_nn]
        have := hV.teNext_pos; dsimp only [I3, I4] at *; wr_omega
      · have hp0 := (hP4.other_half_pres _
          (hno_h (2 * (I.S.teNext + countIntEdges I.St te)) (by wr_omega))).2
        have hhc := (hP2.rel.copied _ hv.1 hv.2.1 hint.2.2.2.1).1
        have hlt0 := countIntNodes_lt_of_int I.St hv.1 ⟨hv.2.1, hint.2.2.2.1⟩
        rw [hP4.unchanged.2.2.2.2.2.2.2.2.2.2.1, hP4.unchanged.2.2.2.2.2.2.2.2.2.1,
          hct.2.2.2.2.2.2.1, hct.2.2.2.2.1, hp0, hct.2.1, hhc, hS1_nn]
        have := hV.teNext_pos; dsimp only [I3, I4] at *; wr_omega
    · have hu := hleaf_to_hU l hl0 hlf
      have hactU := (hdll_t.2.2.1 _).mp hu.2.1
      have hvS := hV.te_valid _ hactU.1.1
      have hte_lt := hactU.1.1.2.1
      have ho3 := hP3.old_te_pres _ (by rw [hS2_te]; exact hte_lt)
      wr_set hU := I.S.eToH.getD (I.St.nLeafEdge.getD l 0) 0
      have hopp_not_t : I.S.hOpp.getD hU 0 ∉ I.S.nodeHalfEdges I.t := fun hm => by
        have h1 := ((hdll_t.2.2.1 _).mp hm).2
        rcases hactU.1.2 with c | c
        · rw [congrArg (fun k => I.S.hOpp.getD k 0) c, hvS.2.2.2.2.2.1] at h1
          exact hvS.2.2.2.2.1 ((congrArg (fun k => I.S.hNode.getD k 0) c).symm.trans hactU.2 |>.trans h1.symm)
        · rw [congrArg (fun k => I.S.hOpp.getD k 0) c, hvS.2.2.2.2.2.2.1] at h1
          exact hvS.2.2.2.2.1 (h1.trans ((congrArg (fun k => I.S.hNode.getD k 0) c).symm.trans hactU.2).symm)
      have hno_opp : ∀ l' < I.St.nodeNext, isLeafNode I.St l' →
          S3.eToH.getD (I.St.nLeafEdge.getD l' 0) 0 ≠ I.S.hOpp.getD hU 0 := by
        intro l' hl' hlf' heq
        have hu' := hleaf_to_hU l' hl' hlf'
        have h3e := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu'.2.2.2).1)).2.2.trans (by rw [hS2_e2H])
        rw [h3e] at heq; exact hopp_not_t (heq ▸ hu'.2.1)
      have hp4_opp := (hP4.other_half_pres _ hno_opp).2
      rw [hP4.unchanged.2.2.2.2.2.2.2.2.2.2.1, hP4.unchanged.2.2.2.2.2.2.2.2.2.1]
      rcases hactU.1.2 with c | c
      · rw [c, ho3.2.2.2.2.2.2.2.1, ho3.2.2.2.2.2.1]; dsimp only [I3]; rw [hS2_hE, hS2_hO]
        have h21 : S4.hNode.getD (I.S.hOpp.getD (2 * I.S.hEdge.getD hU 0) 0) 0 =
            I.S.hNode.getD (2 * I.S.hEdge.getD hU 0 + 1) 0 := by
          rw [← c, hp4_opp, c, hvS.2.2.2.2.2.1]
          exact ho3.2.2.2.2.1.trans (by dsimp only [I3]; rw [hS2_hN])
        rw [h21, hvS.2.2.2.2.2.1]
        have := hactU.1.1.1; have := hvS.2.2.1; dsimp only [I3, I4] at *; wr_omega
      · rw [c, ho3.2.2.2.2.2.2.2.2.1, ho3.2.2.2.2.2.2.1]; dsimp only [I3]; rw [hS2_hE, hS2_hO]
        have h20 : S4.hNode.getD (I.S.hOpp.getD (2 * I.S.hEdge.getD hU 0 + 1) 0) 0 =
            I.S.hNode.getD (2 * I.S.hEdge.getD hU 0) 0 := by
          rw [← c, hp4_opp, c, hvS.2.2.2.2.2.2.1]
          exact ho3.2.2.2.1.trans (by dsimp only [I3]; rw [hS2_hN, hvS.2.2.2.2.2.2.2.2])
        rw [h20, hvS.2.2.2.2.2.2.1]
        have := hactU.1.1.1; have := hvS.1; dsimp only [I3, I4] at *; wr_omega
  have p5e : S4.StructValid := hP4.structV
  -- Phase 5: `rNew := recompParW(sbdDescP, t, nodeNext0, qBufP)`
  let I5 : RecompParIn := ⟨I.L, S4, I.t, I.S.nodeNext, I.qBuf0, nodeSlots⟩
  sep_step from I5
  clear p5a p5b p5c p5d p5e
  have hq'_len : qBuf'.length = I.qBuf0.length := by assumption
  have hP5 : RecompParPost I5 S5 := by assumption
  have hAdS5 : I.L.AddrsOk S5 w := by assumption
  have ⟨hRep, hhg_eN, hhg_iN, hhg_nE, hhg_tI, hhg_vD⟩ := isReplacedState_of_phases hV ht_cap ht_act ht_deg hVAt
    hP1 hP2 hP3 hP4 hP5 hinit_iff (fun x hx hA hL => (hnslots_ok x hx hA hL).1)
  have ⟨hVA', _, hadh_le, _⟩ := isReplacedState_valid hVA ht_cap ht_act ht_deg hVAt hRep
  have hsumLeaf_eq : sumLeafInc S3 I.St I.St.nodeNext = sumLeafInc I.S I.St I.St.nodeNext := by
    have haux : ∀ k ≤ I.St.nodeNext, sumLeafInc S3 I.St k = sumLeafInc I.S I.St k := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        unfold sumLeafInc; rw [ih (by wr_omega)]
        split_ifs with h
        · have hu := hleaf_to_hU k (by wr_omega) ⟨by wr_omega, h.1, h.2⟩
          have hp3 := (hP3.old_hg_pres _ (by rw [hS2_hg]; exact (hV.hg_valid.mem_edges_iff.mp hu.2.2.2).1)).2.1
          dsimp only; rw [hp3]; dsimp only [I3]; rw [hS2_hg]
        · rfl
    exact haux I.St.nodeNext le_rfl
  have hsumDeg_eq : sumDegRange S4 I.S.nodeNext S4.nodeNext =
      ∑ x ∈ Finset.range I.St.nodeNext,
        if I.St.nActive.getD x 0 = 1 ∧ I.St.nIsLeaf.getD x 0 = 0 then I.St.nDeg.getD x 0 + 1 else 0 := by
    refine sumDegRange_eq_sum_int hS4_nn fun x hx hA hL => ?_
    have hc := hP2.rel.copied x hx hA hL; rw [hS1_nn] at hc
    rw [hP4.unchanged.2.2.1, hP3.nodes_pres.2.2.2.1]; exact hc.2.2.2.1
  sep_run
  dsimp only [I3, I4, I5]
  unfold replaceNodeWork
  rw [hsumLeaf_eq, hsumDeg_eq]
  wr_omega


end MinorDecomp
