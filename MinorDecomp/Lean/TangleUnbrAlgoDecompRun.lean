module

public import MinorDecomp.Lean.TangleUnbrAlgoPostRun
public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStar
public import MinorDecomp.Lean.TangleUnbrAlgoSeedCost
import MinorDecomp.Lean.TangleUnbrAlgoCopyBudget
import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarData
import MinorDecomp.Lean.TangleUnbrAlgoStarValid
import MinorDecomp.Lean.TangleUnbrAlgoStarRoom
import MinorDecomp.Lean.SBDReplaceMath
import MinorDecomp.Wram.FastArithHook

/-!
# Complete Word-RAM algorithm for Korhonen, Lemma 11.4 (`lem:algfromunbrtotangunbr`)

This file implements and verifies `connChipDecomp` (together with its two helpers
`connChipDecompMeta` and `connChipDecompPrep`), which takes a stored superbranch decomposition
`S_src` of `G`, an active internal node `t` whose torso is `(s, kB + 1)`-unbreakable of rank
`≤ r`, and a zeroed workspace tank at `workP`, and produces a valid stored superbranch
decomposition `S'` of `S_src.torsoHGraph t` at `starH` such that:

* every internal torso of `S'` is `(kB + 1)`-tangle-unbreakable,
* every internal separation of `S'` is doubly well-linked of order `≤ max kB r`,
* `adhSize(S') ≤ max kB r`,
* `∀ i < S'.vNext, S'.vGlob.getD i 0 < S_src.vNext`,
* `S'` fits within explicit capacities in `s^{O(kB + 1 + r)} · (‖torso(t)‖ + 1)` space and time.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Capacities, workspace bound, and step cost for Lemma 11.4 -/

/-- Collapse a proved pure assertion `⌜P⌝` to `1`. -/
private lemma decomp_pure_eq_one {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  ext h' c'; constructor
  · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨h, rfl, rfl⟩

def connChipDecompCapN (m : ℕ) : ℕ := 2 * m + 1
def connChipDecompCapTE (m : ℕ) : ℕ := 2 * m + 2
def connChipDecompCapA (s r m size0 : ℕ) : ℕ := 1 + size0 + m * (3 * (s + 1) ^ r * r)
def connChipDecompCapV (s r m size0 : ℕ) : ℕ := size0 + m * (2 * (3 * (s + 1) ^ r * r))
def connChipDecompCapE (s r m : ℕ) : ℕ := m + 1 + m * (3 * (s + 1) ^ r + 2)
def connChipDecompCapI (s r m size0 : ℕ) : ℕ := 1 + size0 + m * (3 * (3 * (s + 1) ^ r * r))

/-- Upper bound on the contiguous workspace tank consumed by `connChipDecomp`. -/
def connChipDecompMaxSpace (s kB r m size0 : ℕ) : ℕ :=
  let capN := connChipDecompCapN m
  let capTE := connChipDecompCapTE m
  let capA := connChipDecompCapA s r m size0
  let capV := connChipDecompCapV s r m size0
  let capE := connChipDecompCapE s r m
  let capI := connChipDecompCapI s r m size0
  19 + m + 4 * size0 +
  hgSpace size0 (2 * (m + 1)) (1 + 2 * r * (m + 1)) +
  sbdSpace capN capTE capA capV capE capI 0 +
  connChipPostStarSpace s kB r m capN capE

/-- Exact step cost bound for `connChipDecomp`. -/
def connChipDecompCost (s kB r m size0 : ℕ) : ℕ :=
  (20 * r + 80 * kB + 750) +
  (4000 * size0 + 7700) +
  connChipRunFromStarCost s kB r m (connChipDecompCapV s r m size0) + 120

/-! ## Separation-logic splitting of `sbdAssn` for `connChipPrepareStar` -/

/-- Frame box holding every array of `sbdAssn L S` not owned by `connChipPrepareStar`. -/
def sbdPrepFrameBox (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  (Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
   Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize) *
  (Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
   Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hOppP S.hOpp * Assn.list L.hPrevP S.hPrev) *
  sbdAdhAssn L S *
  (Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark)

lemma sbdAssn_split_prepareStar (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      hgAssn L.hgL S.hg * SBDState.collectAssn L S * Assn.list L.hNodeP S.hNode *
      sbdPrepFrameBox L S := by
  let a1 := Assn.list L.descP L.descList *
    Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root]
  let a2 := Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
    Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize
  let a3 := Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
    Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hOppP S.hOpp * Assn.list L.hPrevP S.hPrev
  let a4 := Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark
  have hNode : sbdNodeAssn L S = a2 * (Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead) := by
    unfold sbdNodeAssn; dsimp only [a2]; ac_rfl
  have hEdge : sbdEdgeAssn L S =
      a3 * Assn.list L.hNodeP S.hNode *
      (Assn.list L.hEdgeP S.hEdge * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE) := by
    unfold sbdEdgeAssn; dsimp only [a3]; ac_rfl
  have hArena : sbdArenaAssn L S = hgAssn L.hgL S.hg * a4 := by
    unfold sbdArenaAssn; dsimp only [a4]; ac_rfl
  have hCol : SBDState.collectAssn L S =
      (Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead) *
      (Assn.list L.hEdgeP S.hEdge * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE) := by
    unfold SBDState.collectAssn; ac_rfl
  have hBox : sbdPrepFrameBox L S = a1 * a2 * a3 * sbdAdhAssn L S * a4 := by
    unfold sbdPrepFrameBox; dsimp only [a1, a2, a3, a4]
  unfold sbdAssn
  rw [hNode, hEdge, hArena, hCol, hBox]
  change a1 * _ * _ * sbdAdhAssn L S * _ = _
  ac_rfl

/-- Split `sbdAssn L S` to read `descP`, `hdrP`, `nDegP`, and `nSizeP` in `connChipDecompMeta`. -/
private def sbdMetaFrameBox (L : SBDLayout) (S : SBDState) : Assn :=
  (Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
   Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nParEdgeP S.nParEdge *
   Assn.list L.nEdgeHeadP S.nEdgeHead) *
  sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S

private lemma sbdAssn_split_meta (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize *
      sbdMetaFrameBox L S := by
  let r := Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
    Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nParEdgeP S.nParEdge *
    Assn.list L.nEdgeHeadP S.nEdgeHead
  have hNode : sbdNodeAssn L S = Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize * r := by
    unfold sbdNodeAssn; dsimp only [r]; ac_rfl
  unfold sbdAssn sbdMetaFrameBox
  rw [hNode]
  change _ = _ * (r * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S)
  ac_rfl

/-- Split `sbdPrepFrameBox` to expose `descP` for reading the 7 array pointers in `connChipDecompPrep`. -/
private def sbdPrepFrameNoDesc (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  (Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
   Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize) *
  (Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
   Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hOppP S.hOpp * Assn.list L.hPrevP S.hPrev) *
  sbdAdhAssn L S *
  (Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark)

private lemma sbdPrepFrameBox_split_desc (L : SBDLayout) (S : SBDState) :
    sbdPrepFrameBox L S = Assn.list L.descP L.descList * sbdPrepFrameNoDesc L S := by
  unfold sbdPrepFrameBox sbdPrepFrameNoDesc; simp only [mul_assoc]

/-! ## Input bundle and bundled precondition for `connChipDecomp` -/

/-- Input bundle for `connChipDecompSpec` (Korhonen, Lemma 11.4). -/
structure ConnChipDecompIn where
  G : HGraph ℕ ℕ
  L_src : SBDLayout
  S_src : SBDState
  t : ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  capVG : ℕ
  gmP : ℕ
  totalTank : ℕ

/-- Bundled precondition for `connChipDecompSpec`. -/
structure ConnChipDecompOk (w : ℕ) (I : ConnChipDecompIn) (workP outResP : ℕ) : Prop where
  hVA_src : I.S_src.ValidAdh I.G
  ht_cap : I.t < I.S_src.capN
  ht_act : I.S_src.nActive.getD I.t 0 = 1
  ht_deg : 2 ≤ I.S_src.activeTree.degree ⟨I.t, ht_cap, ht_act⟩
  hks : I.kB + 1 ≤ I.s
  hkB_le_r : I.kB ≤ I.r
  hUnbr : (I.S_src.torsoHGraph I.t).IsUnbreakable I.s (I.kB + 1)
  hRank : (I.S_src.torsoHGraph I.t).rank ≤ I.r
  hCapVG : I.S_src.hg.capV ≤ I.capVG
  hAddrs_src : I.L_src.AddrsOk I.S_src w
  hTankLen : connChipDecompMaxSpace I.s I.kB I.r
      (I.S_src.nDeg.getD I.t 0) (I.S_src.nSize.getD I.t 0) ≤ I.totalTank
  hWorkAddr : workP + I.totalTank + 2 < 2 ^ w
  hOutAddr : outResP + 2 < 2 ^ w
  hGeomFit : (I.s + I.kB + 4) * connChipSeedStride I.s I.kB I.r + 2 < 2 ^ w
  h28 : 28 < 2 ^ w
  hGmW : I.gmP + I.capVG < 2 ^ w

/-- Pure helper: basic torso size, degree, and word-fit facts derived from `ConnChipDecompOk`. -/
lemma decomp_basic_facts {w : ℕ} {I : ConnChipDecompIn} {workP outResP : ℕ}
    (hOk : ConnChipDecompOk w I workP outResP) :
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    let C := connChipTorsoEdges I.S_src I.t
    let n := (I.S_src.hg.toHGraph.edgeVerts C.toFinset).card
    I.S_src.nIsLeaf.getD I.t 0 = 0 ∧
    3 ≤ m ∧
    C.length = m ∧
    (I.S_src.nodeHalfEdges I.t).length = m ∧
    C.Nodup ∧ C.toFinset = I.S_src.torsoEdgeSet I.t ∧
    (∀ e ∈ C, e ∈ I.S_src.hg.toHGraph.edges) ∧
    (I.S_src.torsoHGraph I.t).edges.card = m ∧
    (I.S_src.torsoHGraph I.t).size ≤ size0 ∧
    (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum ≤ size0 ∧
    n ≤ size0 ∧
    m ≤ size0 ∧
    edgeSetWork I.S_src.hg.toHGraph C ≤ size0 + 1 ∧
    I.S_src.hg.toHGraph.lam C.toFinset = 0 ∧
    1 + (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum + I.S_src.hg.toHGraph.lam C.toFinset ≤
      1 + 2 * I.r * (m + 1) ∧
    size0 = (hOk.hVA_src.1.toSBD.torso ⟨I.t, hOk.ht_cap, hOk.ht_act⟩).size := by
  intro m size0 C n
  have hV := hOk.hVA_src.1
  let tN : I.S_src.ActiveNode := ⟨I.t, hOk.ht_cap, hOk.ht_act⟩
  have ht_deg : 2 ≤ I.S_src.activeTree.degree tN := hOk.ht_deg
  have hnl : I.S_src.nIsLeaf.getD I.t 0 = 0 := by
    have hlf := hV.leaf_flag tN
    rcases hlf.2 with h0 | h1v
    · exact h0
    · exfalso
      have hle := hlf.1.mp h1v
      wr_omega
  have hfull := connChipTorsoEdges_facts hV hOk.ht_cap hOk.ht_act hnl
  have hnhLen : (I.S_src.nodeHalfEdges I.t).length = m :=
    (hV.node_dll I.t hOk.ht_cap hOk.ht_act).2.1
  have hCLen : C.length = m := hfull.2.2.trans hnhLen
  have hCsub : ∀ e ∈ C, e ∈ I.S_src.hg.toHGraph.edges := by
    intro e he
    have heT : e ∈ I.S_src.torsoEdgeSet I.t := hfull.2.1 ▸ List.mem_toFinset.mpr he
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heT)
    exact (hV.arena_edge_of_half tN ht_deg h hh).1
  have hcs := torsoHGraph_card_and_size hOk.hVA_src hOk.ht_cap hOk.ht_act ht_deg
  have hSizeEq : size0 = (hV.toSBD.torso tN).size :=
    SBDState.nSize_eq_torso_size hV hOk.hVA_src.2 ht_deg
  have hEdgesCard : (I.S_src.torsoHGraph I.t).edges.card = m := by
    have h1 : (I.S_src.torsoHGraph I.t).edges = C.toFinset := hfull.2.1.symm
    rw [h1, List.toFinset_card_of_nodup hfull.1, hCLen]
  have hdeg_eq : m = I.S_src.activeTree.degree tN := by
    have h1 : (I.S_src.torsoHGraph I.t).edges.card = (hV.toSBD.torso tN).edges.card := hcs.1
    rw [hEdgesCard] at h1
    have h2 : (hV.toSBD.torso tN).edges.card = I.S_src.activeTree.degree tN := by
      change (I.S_src.activeTree.neighborFinset tN).card = I.S_src.activeTree.degree tN
      exact SimpleGraph.card_neighborFinset_eq_degree (G := I.S_src.activeTree) (v := tN)
    exact h1.trans h2
  have hm3 : 3 ≤ m := by
    rcases hV.supercubic tN with hle1 | hge3
    · exfalso; wr_omega
    · wr_omega
  have hTorsoSz : (I.S_src.torsoHGraph I.t).size ≤ size0 := hSizeEq ▸ hcs.2
  have hSumInc_eq : (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum =
      ∑ e ∈ (I.S_src.torsoHGraph I.t).edges, ((I.S_src.torsoHGraph I.t).inc e).card := by
    rw [← List.sum_toFinset _ hfull.1]
    have hE : C.toFinset = I.S_src.torsoEdgeSet I.t := hfull.2.1
    change ∑ e ∈ C.toFinset, (I.S_src.hg.toHGraph.inc e).card = _
    rw [hE]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [SBDState.torsoHGraph_inc_of_mem he]
  have hSizeForm : (I.S_src.torsoHGraph I.t).size =
      m + (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum := by
    unfold HGraph.size; rw [hEdgesCard, hSumInc_eq]
  have hSumLe : (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum ≤ size0 := by wr_omega
  have hmLe : m ≤ size0 := by wr_omega
  have hnLe : n ≤ size0 := by
    have h1 : n ≤ (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum := by
      have : n = (C.toFinset.biUnion fun e => I.S_src.hg.toHGraph.inc e).card := rfl
      rw [this]
      calc (C.toFinset.biUnion fun e => I.S_src.hg.toHGraph.inc e).card
          ≤ ∑ e ∈ C.toFinset, (I.S_src.hg.toHGraph.inc e).card := Finset.card_biUnion_le
        _ = (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum := List.sum_toFinset _ hfull.1
    wr_omega
  have hWorkLe : edgeSetWork I.S_src.hg.toHGraph C ≤ size0 + 1 := by
    have hmap : ∀ (ls : List ℕ), (ls.map fun e => (I.S_src.hg.toHGraph.inc e).card + 1).sum =
        (ls.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum + ls.length := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih => simp [ih]; wr_omega
    unfold edgeSetWork; rw [hmap, hCLen]; wr_omega
  have hLam0 : I.S_src.hg.toHGraph.lam C.toFinset = 0 := by
    have hE : C.toFinset = I.S_src.torsoEdgeSet tN.val := hfull.2.1
    rw [hE]
    exact connChipTorso_lam_eq_zero hOk.hVA_src ht_deg
  have hIncCap : 1 + (C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum +
      I.S_src.hg.toHGraph.lam C.toFinset ≤ 1 + 2 * I.r * (m + 1) := by
    have hSumR := connChipCopy_torso_sum_inc hfull.2.1 hOk.hRank
    rw [hCLen] at hSumR
    rw [hLam0, Nat.add_zero]
    have : I.r * m ≤ 2 * I.r * (m + 1) := by wr_nlinarith only [hm3]
    dsimp only [C] at *
    wr_omega
  exact ⟨hnl, hm3, hCLen, hnhLen, hfull.1, hfull.2.1, hCsub, hEdgesCard,
    hTorsoSz, hSumLe, hnLe, hmLe, hWorkLe, hLam0, hIncCap, hSizeEq⟩

/-- Pure helper: derive every word-fit bound needed by `connChipDecompMeta`, `connChipDecompPrep`,
and `connChipDecomp` directly from `ConnChipDecompOk`. -/
private structure DecompWordBounds (w s kB r m size0 workP : ℕ) : Prop where
  hT_pos : 3 ≤ 3 * (s + 1) ^ r
  hCapN : connChipDecompCapN m + 2 < 2 ^ w
  hCapTE : 2 * (connChipDecompCapTE m + 1) < 2 ^ w
  hCapA : connChipDecompCapA s r m size0 + 2 < 2 ^ w
  hCapV : connChipDecompCapV s r m size0 + 2 < 2 ^ w
  hCapE : connChipDecompCapE s r m + 2 < 2 ^ w
  hCapI : connChipDecompCapI s r m size0 + 2 < 2 ^ w
  hCapI_E : connChipDecompCapI s r m size0 + connChipDecompCapE s r m + 3 < 2 ^ w
  hTr : 3 * (s + 1) ^ r * r < 2 ^ w
  h2Tr : 2 * (3 * (s + 1) ^ r * r) < 2 ^ w
  h3Tr : 3 * (3 * (s + 1) ^ r * r) < 2 ^ w
  hMTr : m * (3 * (s + 1) ^ r * r) < 2 ^ w
  hM2Tr : m * (2 * (3 * (s + 1) ^ r * r)) < 2 ^ w
  hM3Tr : m * (3 * (3 * (s + 1) ^ r * r)) < 2 ^ w
  hMT2 : m * (3 * (s + 1) ^ r + 2) < 2 ^ w
  hPre : workP + 19 + m + 4 * size0 + 2 < 2 ^ w
  hSizeFit : (r + 1) * (m + 1) + 3 * (s + 1) ^ r * r + 2 < 2 ^ w
  hTrFit : 1 + 2 * r * (3 * (s + 1) ^ r + 1) + 2 < 2 ^ w
  hTSumFit : 3 * (s + 1) ^ r + 2 * (3 * (s + 1) ^ r * r) + 2 < 2 ^ w
  h2m5 : 2 * m + 5 < 2 ^ w
  h17 : 17 < 2 ^ w

private lemma decompWordBounds_of_ok {w s kB r m size0 workP totalTank : ℕ}
    (hm3 : 3 ≤ m) (hTank : connChipDecompMaxSpace s kB r m size0 ≤ totalTank)
    (hWork : workP + totalTank + 2 < 2 ^ w) (h28 : 28 < 2 ^ w) :
    DecompWordBounds w s kB r m size0 workP := by
  let T := 3 * (s + 1) ^ r
  have hT_pos : 3 ≤ T := by
    have := Nat.one_le_pow r (s + 1) (by wr_omega); dsimp only [T]; wr_omega
  have hMax : workP + connChipDecompMaxSpace s kB r m size0 + 2 < 2 ^ w := by wr_omega
  let capN := connChipDecompCapN m
  let capTE := connChipDecompCapTE m
  let capA := connChipDecompCapA s r m size0
  let capV := connChipDecompCapV s r m size0
  let capE := connChipDecompCapE s r m
  let capI := connChipDecompCapI s r m size0
  have hSbd_le : sbdSpace capN capTE capA capV capE capI 0 ≤
      connChipDecompMaxSpace s kB r m size0 := by
    unfold connChipDecompMaxSpace; dsimp only [capN, capTE, capA, capV, capE, capI]; wr_omega
  have hHg_le : hgSpace size0 (2 * (m + 1)) (1 + 2 * r * (m + 1)) ≤
      connChipDecompMaxSpace s kB r m size0 := by
    unfold connChipDecompMaxSpace; dsimp only; wr_omega
  have hPost_le : connChipPostStarSpace s kB r m capN capE ≤
      connChipDecompMaxSpace s kB r m size0 := by
    unfold connChipDecompMaxSpace; dsimp only [capN, capE]; wr_omega
  have hPre_le : 19 + m + 4 * size0 ≤ connChipDecompMaxSpace s kB r m size0 := by
    unfold connChipDecompMaxSpace; dsimp only; wr_omega
  have hSbdExp : 7 * capN + 15 * capTE + 2 * capA + 4 * capV + 5 * capE + 5 * capI ≤
      sbdSpace capN capTE capA capV capE capI 0 := by
    unfold sbdSpace hgSpace; wr_omega
  have hHgExp : 5 * (1 + 2 * r * (m + 1)) ≤
      hgSpace size0 (2 * (m + 1)) (1 + 2 * r * (m + 1)) := by
    unfold hgSpace; wr_omega
  have hPostExp : T + 2 * T * r + m * (50 * (r + 1) * (T + 1)) ≤
      connChipPostStarSpace s kB r m capN capE := by
    unfold connChipPostStarSpace; dsimp only [T]; wr_omega
  have h2Tr_eq : 2 * (T * r) = 2 * T * r := by ring
  have hTr_le : T * r ≤ m * (T * r) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2Tr_le : 2 * (T * r) ≤ m * (2 * (T * r)) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h3Tr_le : 3 * (T * r) ≤ m * (3 * (T * r)) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hTrFit_le : 1 + 2 * r * (T + 1) ≤ m * (50 * (r + 1) * (T + 1)) := by
    have h1 : 1 + 2 * r * (T + 1) ≤ 50 * (r + 1) * (T + 1) := by
      have : 2 * r * (T + 1) + 1 ≤ (2 * r + 1) * (T + 1) := by wr_nlinarith only [hT_pos]
      have : (2 * r + 1) * (T + 1) ≤ 50 * (r + 1) * (T + 1) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    exact h1.trans (Nat.le_mul_of_pos_left _ (by wr_omega))
  have hSizeFit_le : (r + 1) * (m + 1) + T * r ≤
      (1 + 2 * r * (m + 1)) + capE + capA := by
    have h1 : (r + 1) * (m + 1) = r * (m + 1) + (m + 1) := by ring
    have h2 : r * (m + 1) ≤ 1 + 2 * r * (m + 1) := by wr_nlinarith only [hm3]
    have h3 : m + 1 ≤ capE := by unfold capE connChipDecompCapE; wr_omega
    have h4 : T * r ≤ capA := by
      change T * r ≤ 1 + size0 + m * (T * r); wr_omega
    wr_omega
  have hCapN_def : capN = 2 * m + 1 := rfl
  have hCapTE_def : capTE = 2 * m + 2 := rfl
  have hCapA_def : capA = 1 + size0 + m * (T * r) := rfl
  have hCapV_def : capV = size0 + m * (2 * (T * r)) := rfl
  have hCapE_def : capE = m + 1 + m * (T + 2) := rfl
  have hCapI_def : capI = 1 + size0 + m * (3 * (T * r)) := rfl
  dsimp only [capN, capTE, capA, capV, capE, capI, T] at *
  refine ⟨hT_pos, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-! ## Helper 1: `connChipDecompMeta` -/

/-- Read `srcVNext`, `m`, `size0` from `srcDescP`, call `geomP(s, kB, r, workP)`, compute the
star capacities `capN..capI`, and store `[srcVNext, m, size0, capN, capTE, capA, capV, capE, capI]`
at `workP[5..13]`. -/
wram_def connChipDecompMeta (geomP : ℕ) (srcDescP, t, s, kB, r, workP) {
  hdrP := mem[srcDescP]
  nDegP := mem[srcDescP + 5]
  nSizeP := mem[srcDescP + 6]
  srcVNext := mem[hdrP + 3]
  m := mem[nDegP + t]
  size0 := mem[nSizeP + t]
  z := geomP(s, kB, r, workP)
  T := mem[workP]
  Tr := T * r
  mem[workP + 5] := srcVNext
  mem[workP + 6] := m
  mem[workP + 7] := size0
  mem[workP + 8] := 2 * m + 1
  mem[workP + 9] := 2 * m + 2
  mem[workP + 10] := (1 + size0) + m * Tr
  mem[workP + 11] := size0 + m * (2 * Tr)
  mem[workP + 12] := (m + 1) + m * (T + 2)
  mem[workP + 13] := (1 + size0) + m * (3 * Tr)
  return 0
}

def connChipDecompMetaSpec (w : ℕ) : Spec (ConnChipDecompIn × ℕ × ℕ) where
  pre := fun (I, workP, outResP) args =>
    ⌜args = [I.L_src.descP, I.t, I.s, I.kB, I.r, workP] ∧
      ConnChipDecompOk w I workP outResP⌝ *
    sbdAssn I.L_src I.S_src *
    Assn.list workP (List.replicate 14 0)
  post := fun (I, workP, _outResP) args res =>
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    ⌜args = [I.L_src.descP, I.t, I.s, I.kB, I.r, workP] ∧ res = 0⌝ *
    sbdAssn I.L_src I.S_src *
    (workP ↦ 3 * (I.s + 1) ^ I.r) *
    (workP + 1 ↦ connChipSeedSlotWidth I.s I.kB I.r) *
    (workP + 2 ↦ connChipSeedOutLen I.s I.kB I.r) *
    (workP + 3 ↦ connChipSeedWorkW I.s I.kB I.r) *
    (workP + 4 ↦ connChipSeedStride I.s I.kB I.r) *
    Assn.list (workP + 5) [I.S_src.vNext, m, size0,
      connChipDecompCapN m, connChipDecompCapTE m,
      connChipDecompCapA I.s I.r m size0, connChipDecompCapV I.s I.r m size0,
      connChipDecompCapE I.s I.r m, connChipDecompCapI I.s I.r m size0]

private lemma list_14_rep_split (p : ℕ) :
    Assn.list p (List.replicate 14 0) =
      ((p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) * (p + 3 ↦ 0) * (p + 4 ↦ 0)) *
      Assn.list (p + 5) (List.replicate 9 0) := by
  have h : List.replicate 14 0 = List.replicate 5 0 ++ List.replicate 9 0 := rfl
  rw [h, Assn.list_append, List.length_replicate]
  simp only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc]

private def geomOutBox (p s kB r : ℕ) : Assn :=
  (p ↦ 3 * (s + 1) ^ r) *
  (p + 1 ↦ connChipSeedSlotWidth s kB r) *
  (p + 2 ↦ connChipSeedOutLen s kB r) *
  (p + 3 ↦ connChipSeedWorkW s kB r) *
  (p + 4 ↦ connChipSeedStride s kB r)

private lemma geomOutBox_def (p s kB r : ℕ) :
    geomOutBox p s kB r =
      (p ↦ 3 * (s + 1) ^ r) *
      (p + 1 ↦ connChipSeedSlotWidth s kB r) *
      (p + 2 ↦ connChipSeedOutLen s kB r) *
      (p + 3 ↦ connChipSeedWorkW s kB r) *
      (p + 4 ↦ connChipSeedStride s kB r) := rfl

private lemma list_9_rep_split (p : ℕ) :
    Assn.list (p + 5) (List.replicate 9 0) =
      ((p + 5 ↦ 0) * (p + 6 ↦ 0) * (p + 7 ↦ 0) * (p + 8 ↦ 0) * (p + 9 ↦ 0)) *
      Assn.list (p + 10) (List.replicate 4 0) := by
  have h : List.replicate 9 0 = List.replicate 5 0 ++ List.replicate 4 0 := rfl
  rw [h, Assn.list_append, List.length_replicate]
  simp only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc]

private lemma list_4_rep_open (p : ℕ) :
    Assn.list (p + 10) (List.replicate 4 0) =
      (p + 10 ↦ 0) * (p + 11 ↦ 0) * (p + 12 ↦ 0) * (p + 13 ↦ 0) := by
  simp only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc]

private def metaFirst5Box (p a0 a1 a2 a3 a4 : ℕ) : Assn :=
  (p + 5 ↦ a0) * (p + 6 ↦ a1) * (p + 7 ↦ a2) * (p + 8 ↦ a3) * (p + 9 ↦ a4)

private lemma metaFirst5Box_def (p a0 a1 a2 a3 a4 : ℕ) :
    metaFirst5Box p a0 a1 a2 a3 a4 =
      (p + 5 ↦ a0) * (p + 6 ↦ a1) * (p + 7 ↦ a2) * (p + 8 ↦ a3) * (p + 9 ↦ a4) := rfl

private lemma list_9_open (p a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8] =
      (p ↦ a0) * (p + 1 ↦ a1) * (p + 2 ↦ a2) * (p + 3 ↦ a3) * (p + 4 ↦ a4) *
      (p + 5 ↦ a5) * (p + 6 ↦ a6) * (p + 7 ↦ a7) * (p + 8 ↦ a8) := by
  simp only [Assn.list, mul_one, mul_assoc]

theorem connChipDecompMeta_meets {w : ℕ} {prog : Program} {f geomP : ℕ}
    (hp : prog.procs[f]? = some (connChipDecompMeta geomP))
    (hgeom : Meets w prog geomP ((connChipCalcGeomSpec w).withCost fun x _ =>
      20 * x.2.2 + 80 * x.2.1 + 550)) :
    Meets w prog f ((connChipDecompMetaSpec w).withCost fun x _ =>
      20 * x.1.r + 80 * x.1.kB + 750) := by
  sep_enter ⟨I, workP, outResP⟩ with hOk
  have hBas := decomp_basic_facts hOk
  have hWB := decompWordBounds_of_ok (w := w) (s := I.s) (kB := I.kB) (r := I.r)
    (m := I.S_src.nDeg.getD I.t 0) (size0 := I.S_src.nSize.getD I.t 0)
    (workP := workP) (totalTank := I.totalTank)
    hBas.2.1 hOk.hTankLen hOk.hWorkAddr hOk.h28
  have hSV := hOk.hVA_src.1.toStructValid
  have hAd := hOk.hAddrs_src
  have hDescLen : I.L_src.descList.length = 23 := rfl
  have hDescW : I.L_src.descP + I.L_src.descList.length < 2 ^ w := hAd.descP
  have hHdrLen : [I.S_src.nodeNext, I.S_src.teNext, I.S_src.adhNext, I.S_src.vNext, I.S_src.root].length = 5 := rfl
  have hHdrW : I.L_src.hdrP + 5 < 2 ^ w := hAd.hdrP
  have ht_degL : I.t < I.S_src.nDeg.length := by rw [hSV.len_nDeg]; exact hOk.ht_cap
  have ht_szL : I.t < I.S_src.nSize.length := by rw [hSV.len_nSize]; exact hOk.ht_cap
  have hDegW : I.L_src.nDegP + I.S_src.nDeg.length < 2 ^ w := by rw [hSV.len_nDeg]; exact hAd.nDegP
  have hSzW : I.L_src.nSizeP + I.S_src.nSize.length < 2 ^ w := by rw [hSV.len_nSize]; exact hAd.nSizeP
  have hW14 : workP + 14 < 2 ^ w := by have := hWB.hPre; wr_omega
  sep_apply sbdAssn_split_meta I.L_src I.S_src
  sep_apply list_14_rep_split workP
  -- 1. Load `hdrP`, `nDegP`, `nSizeP`, `srcVNext`, `m`, `size0`.
  sep_step; sep_step; sep_step
  change hdrP = I.L_src.hdrP at hhdrP; rcases hhdrP with rfl
  change nDegP = I.L_src.nDegP at hnDegP; rcases hnDegP with rfl
  change nSizeP = I.L_src.nSizeP at hnSizeP; rcases hnSizeP with rfl
  sep_step; sep_step; sep_step
  sep_apply (sbdAssn_split_meta I.L_src I.S_src).symm
  change srcVNext = I.S_src.vNext at hsrcVNext
  have hm_eq : m = I.S_src.nDeg.getD I.t 0 := by
    rw [hm, List.getD_eq_getElem I.S_src.nDeg 0 ht_degL]
  have hsz_eq : size0 = I.S_src.nSize.getD I.t 0 := by
    rw [hsize0, List.getD_eq_getElem I.S_src.nSize 0 ht_szL]
  clear hSV hAd hDescLen hDescW hHdrLen hHdrW hDegW hSzW hm hsize0 ht_degL ht_szL
  -- 2. Call `geomP(s, kB, r, workP)`, load `T`, compute `Tr`.
  have hks := hOk.hks
  have hGeomFit := hOk.hGeomFit
  have h24 : 24 < 2 ^ w := by have := hOk.h28; wr_omega
  have hTrW : 3 * (I.s + 1) ^ I.r * I.r < 2 ^ w := hWB.hTr
  sep_step from (I.s, I.kB, I.r)
  sep_step
  change T = 3 * (I.s + 1) ^ I.r at hT
  have hTrW' : T * I.r < 2 ^ w := by rw [hT]; exact hTrW
  sep_step
  clear hks hGeomFit h24 hTrW hTrW'
  sep_apply (geomOutBox_def workP I.s I.kB I.r).symm
  -- 3. Store first 5 entries at `workP[5..9]` (`srcVNext, m, size0, 2*m+1, 2*m+2`).
  have hCapN : 2 * m + 1 < 2 ^ w := by
    rw [hm_eq]; exact lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hCapN
  have hCapTE : 2 * m + 2 < 2 ^ w := by
    rw [hm_eq]; have := hWB.hCapTE; unfold connChipDecompCapTE at this; wr_omega
  sep_apply list_9_rep_split workP
  sep_step; sep_step; sep_step; sep_step; sep_step
  clear hCapN hCapTE
  sep_apply (metaFirst5Box_def workP srcVNext m size0 (2 * m + 1) (2 * m + 2)).symm
  -- 4. Store last 4 entries at `workP[10..13]` (`capA, capV, capE, capI`).
  have hT2 : T + 2 < 2 ^ w := by
    rw [hT]
    have h1 : 3 * (I.s + 1) ^ I.r + 2 ≤ I.S_src.nDeg.getD I.t 0 * (3 * (I.s + 1) ^ I.r + 2) :=
      Nat.le_mul_of_pos_left _ (by have := hBas.2.1; wr_omega)
    have := hWB.hMT2; wr_omega
  have h2Tr : 2 * Tr < 2 ^ w := by rw [hTr, hT]; exact hWB.h2Tr
  have h3Tr : 3 * Tr < 2 ^ w := by rw [hTr, hT]; exact hWB.h3Tr
  have hMTr : m * Tr < 2 ^ w := by rw [hm_eq, hTr, hT]; exact hWB.hMTr
  have hM2Tr : m * (2 * Tr) < 2 ^ w := by rw [hm_eq, hTr, hT]; exact hWB.hM2Tr
  have hM3Tr : m * (3 * Tr) < 2 ^ w := by rw [hm_eq, hTr, hT]; exact hWB.hM3Tr
  have hMT2 : m * (T + 2) < 2 ^ w := by rw [hm_eq, hT]; exact hWB.hMT2
  have hCapA : 1 + size0 + m * Tr < 2 ^ w := by
    rw [hm_eq, hsz_eq, hTr, hT]; exact lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hCapA
  have hCapV : size0 + m * (2 * Tr) < 2 ^ w := by
    rw [hm_eq, hsz_eq, hTr, hT]; exact lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hCapV
  have hCapE : m + 1 + m * (T + 2) < 2 ^ w := by
    rw [hm_eq, hT]; exact lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hCapE
  have hCapI : 1 + size0 + m * (3 * Tr) < 2 ^ w := by
    rw [hm_eq, hsz_eq, hTr, hT]; exact lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hCapI
  clear hWB hBas
  sep_apply list_4_rep_open workP
  sep_step; sep_step; sep_step; sep_step
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  dsimp only [Spec.withCost, connChipDecompMetaSpec, Expr.size, Outcome.value]
  rw [decomp_pure_eq_one ⟨rfl, rfl⟩, one_mul, list_9_open, geomOutBox_def, metaFirst5Box_def]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm ($ _)]
  refine Assn.mul_le_mul_of_le (le_of_eq ?_) (Assn.credits_le_gc (by wr_omega))
  rw [hsrcVNext, hm_eq, hsz_eq, hTr, hT]
  dsimp only [connChipDecompCapN, connChipDecompCapTE, connChipDecompCapA,
    connChipDecompCapV, connChipDecompCapE, connChipDecompCapI]
  generalize sbdAssn I.L_src I.S_src = sA
  generalize connChipSeedSlotWidth I.s I.kB I.r = g1
  generalize connChipSeedOutLen I.s I.kB I.r = g2
  generalize connChipSeedWorkW I.s I.kB I.r = g3
  generalize connChipSeedStride I.s I.kB I.r = g4
  generalize 3 * (I.s + 1) ^ I.r = g0
  ac_rfl

/-! ## Helper 2: `connChipDecompPrep` -/

/-- Read capacities from `workP[6..13]` and source pointers from `srcDescP`, carve pre-star
scratch buffers starting at `workP + 14`, call `prepStarP` and `hgEndP`, and store
`dstH, starH, curP` into `workP[7, 9, 10]`. -/
wram_def connChipDecompPrep (prepStarP hgEndP : ℕ) (srcDescP, t, r, gmP, workP) {
  hgDescP := mem[srcDescP + 1]
  nParEdgeP := mem[srcDescP + 7]
  nEdgeHeadP := mem[srcDescP + 8]
  hNodeP := mem[srcDescP + 12]
  hEdgeP := mem[srcDescP + 14]
  hNextP := mem[srcDescP + 16]
  hTorsoEP := mem[srcDescP + 17]
  m := mem[workP + 6]
  size0 := mem[workP + 7]
  capN := mem[workP + 8]
  capTE := mem[workP + 9]
  capA := mem[workP + 10]
  capV := mem[workP + 11]
  capE := mem[workP + 12]
  capI := mem[workP + 13]
  cPtr := workP + 14
  vOutP := cPtr + m
  bdOutP := vOutP + size0
  verticesP := bdOutP + size0
  mappedP := verticesP + size0
  outHdr := mappedP + size0
  singleP := outHdr + 2
  starHdr := singleP + 1
  dstH := starHdr + 2
  curP := prepStarP(hgDescP, nParEdgeP, nEdgeHeadP, hEdgeP, hNextP, hTorsoEP, hNodeP, t,
    cPtr, vOutP, bdOutP, outHdr, dstH, r, m, singleP, verticesP, mappedP, starHdr,
    capN, capTE, capA, capV, capE, capI, gmP)
  starH := hgEndP(dstH)
  mem[workP + 7] := dstH
  mem[workP + 9] := starH
  mem[workP + 10] := curP
  return 0
}

/-- Construct the canonical `ConnChipPrepareStarIn` for `connChipDecomp`. -/
def ConnChipDecompIn.prepStarIn (I : ConnChipDecompIn) : ConnChipPrepareStarIn :=
  let m := I.S_src.nDeg.getD I.t 0
  let size0 := I.S_src.nSize.getD I.t 0
  let C := connChipTorsoEdges I.S_src I.t
  { prep :=
      { G := I.G
        init :=
          { L := I.L_src, S := I.S_src, t := I.t, C := C,
            vOut := List.replicate size0 0, bdOut := List.replicate size0 0,
            dstCapI := 1 + 2 * I.r * (m + 1), s := I.s, k := I.kB + 1, r := I.r }
        A0 := List.replicate m 0 }
    capN := connChipDecompCapN m
    capTE := connChipDecompCapTE m
    capA := connChipDecompCapA I.s I.r m size0
    capV := connChipDecompCapV I.s I.r m size0
    capE := connChipDecompCapE I.s I.r m
    capI := connChipDecompCapI I.s I.r m size0
    capVG := I.capVG
    vertices := List.replicate size0 0
    mapped := List.replicate size0 0
    gmP := I.gmP }

/-- Carve the pre-star scratch buffers (`cPtr..starHdr`) from `Assn.tank (workP + 14) (...)`. -/
private lemma carveDecompPreBuffers (workP m size0 rest : ℕ) :
    Assn.tank (workP + 14) (m + 4 * size0 + 5 + rest) ≤
      Assn.list (workP + 14) (List.replicate m 0) *
      Assn.list (workP + 14 + m) (List.replicate size0 0) *
      Assn.list (workP + 14 + m + size0) (List.replicate size0 0) *
      Assn.list (workP + 14 + m + size0 + size0) (List.replicate size0 0) *
      Assn.list (workP + 14 + m + size0 + size0 + size0) (List.replicate size0 0) *
      (workP + 14 + m + size0 + size0 + size0 + size0 ↦ 0) *
      (workP + 14 + m + size0 + size0 + size0 + size0 + 1 ↦ 0) *
      Assn.list (workP + 14 + m + size0 + size0 + size0 + size0 + 2) [0] *
      (workP + 14 + m + size0 + size0 + size0 + size0 + 2 + 1 ↦ 0) *
      (workP + 14 + m + size0 + size0 + size0 + size0 + 2 + 1 + 1 ↦ 0) *
      Assn.tank (workP + 19 + m + 4 * size0) rest * Assn.gc := by
  let r7 := 2 + rest
  let r6 := 1 + r7
  let r5 := 2 + r6
  let r4 := size0 + r5
  let r3 := size0 + r4
  let r2 := size0 + r3
  let r1 := size0 + r2
  have hEq : m + 4 * size0 + 5 + rest = m + r1 := by dsimp only [r1, r2, r3, r4, r5, r6, r7]; wr_omega
  rw [hEq]
  have chain : ∀ {P Q S T : Assn}, P ≤ Q * S * Assn.gc → S ≤ T * Assn.gc → P ≤ Q * T * Assn.gc := by
    intro P Q S T hP hS
    calc P ≤ Q * S * Assn.gc := hP
      _ ≤ Q * (T * Assn.gc) * Assn.gc := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hS) le_rfl
      _ = Q * T * Assn.gc := by rw [mul_assoc, mul_assoc, Assn.gc_mul_gc, ← mul_assoc]
  have g0 := tank_split_list (workP + 14) m r1
  have g1 := tank_split_list (workP + 14 + m) size0 r2
  have g2 := tank_split_list (workP + 14 + m + size0) size0 r3
  have g3 := tank_split_list (workP + 14 + m + size0 + size0) size0 r4
  have g4 := tank_split_list (workP + 14 + m + size0 + size0 + size0) size0 r5
  have g5 := tank_split_2 (workP + 14 + m + size0 + size0 + size0 + size0) r6
  have g6 : Assn.tank (workP + 14 + m + size0 + size0 + size0 + size0 + 2) (1 + r7) ≤
      Assn.list (workP + 14 + m + size0 + size0 + size0 + size0 + 2) [0] *
      Assn.tank (workP + 14 + m + size0 + size0 + size0 + size0 + 2 + 1) r7 * Assn.gc :=
    tank_split_list _ 1 r7
  have g7 := tank_split_2 (workP + 14 + m + size0 + size0 + size0 + size0 + 2 + 1) rest
  have h67 := chain g6 g7
  have h57 := chain g5 h67
  have h47 := chain g4 h57
  have h37 := chain g3 h47
  have h27 := chain g2 h37
  have h17 := chain g1 h27
  have h07 := chain g0 h17
  have hDst : workP + 14 + m + size0 + size0 + size0 + size0 + 2 + 1 + 2 = workP + 19 + m + 4 * size0 := by wr_omega
  rw [hDst] at h07
  refine le_trans h07 (Assn.mul_le_mul_of_le (le_of_eq ?_) le_rfl)
  simp only [mul_assoc]

def connChipDecompPrepSpec (w : ℕ) : Spec (ConnChipDecompIn × ℕ × ℕ) where
  pre := fun (I, workP, outResP) args =>
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    ⌜args = [I.L_src.descP, I.t, I.r, I.gmP, workP] ∧
      ConnChipDecompOk w I workP outResP⌝ *
    sbdAssn I.L_src I.S_src *
    Assn.list (workP + 5) [I.S_src.vNext, m, size0,
      connChipDecompCapN m, connChipDecompCapTE m,
      connChipDecompCapA I.s I.r m size0, connChipDecompCapV I.s I.r m size0,
      connChipDecompCapE I.s I.r m, connChipDecompCapI I.s I.r m size0] *
    Assn.tank (workP + 14) (I.totalTank - 14) *
    Assn.list I.gmP (List.replicate I.capVG 0)
  post := fun (I, workP, _outResP) args res => ⨆ (copy : HGState) (vs : List ℕ) (bd : List ℕ)
      (n : ℕ) (q : ConnChipStarLoopState),
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    let x := I.prepStarIn
    let dstH := workP + 19 + m + 4 * size0
    let starH := dstH + connChipPrepareSpace x.prep
    let curP := starH + x.starSpace
    let copyL := mkHGLayout dstH copy.capV copy.capE copy.capI
    let starL := mkSBDLayoutG starH x.capN x.capTE x.capA x.capV x.capE x.capI x.gmP
    let S0 := (x.starInput copy vs bd n dstH starH).result q
    let postSp := connChipPostStarSpace I.s I.kB I.r m x.capN x.capE
    let remAfter := I.totalTank - (19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp)
    ⌜args = [I.L_src.descP, I.t, I.r, I.gmP, workP] ∧ res = 0 ∧
      ConnChipRunFromStarOk w ⟨I.G, I.S_src, I.t, x, copy, vs, bd, n, dstH, starH, q, I.s, I.kB, I.r, remAfter⟩ curP workP ∧
      curP + postSp + remAfter = workP + I.totalTank ∧
      curP + postSp ≤ workP + connChipDecompMaxSpace I.s I.kB I.r m size0⌝ *
    sbdAssn I.L_src I.S_src *
    Assn.list (workP + 5) [I.S_src.vNext, m, dstH,
      connChipDecompCapN m, starH, curP, connChipDecompCapV I.s I.r m size0,
      connChipDecompCapE I.s I.r m, connChipDecompCapI I.s I.r m size0] *
    hgAssn copyL copy *
    sbdAssn starL S0 *
    Assn.tank curP (postSp + remAfter)

/-- Pure helper: derive `ConnChipRunFromStarOk` from `ConnChipDecompOk` and the postcondition
of `connChipPrepareStarSpec`. -/
private lemma decomp_post_runOk {w : ℕ} {I : ConnChipDecompIn} {workP outResP : ℕ}
    (hOk : ConnChipDecompOk w I workP outResP)
    {copy : HGState} {vs bd : List ℕ} {n : ℕ} {q : ConnChipStarLoopState}
    (hCopyV : copy.Valid)
    (hCopyUnbr : copy.toHGraph.IsUnbreakable I.s (I.kB + 1))
    (hCopyRank : copy.toHGraph.rank ≤ I.r)
    (hCopySize : copy.toHGraph.size = (I.S_src.torsoHGraph I.t).size)
    (hCopyCapV : copy.capV = (I.S_src.hg.toHGraph.edgeVerts (connChipTorsoEdges I.S_src I.t).toFinset).card)
    (hCopyCapE : copy.capE = 2 * ((connChipTorsoEdges I.S_src I.t).length + 1))
    (hCopyCapI : copy.capI = 1 + 2 * I.r * (I.S_src.nDeg.getD I.t 0 + 1))
    (hCopyEdgeNext : copy.edgeNext = (connChipTorsoEdges I.S_src I.t).length + 1)
    (hCopyIncNext : copy.incNext = 1 + ((connChipTorsoEdges I.S_src I.t).map
        fun e => (I.S_src.hg.toHGraph.inc e).card).sum +
      I.S_src.hg.toHGraph.lam (connChipTorsoEdges I.S_src I.t).toFinset)
    (hnEq : n = (I.S_src.hg.toHGraph.edgeVerts (connChipTorsoEdges I.S_src I.t).toFinset).card)
    (hStarData : connChipStarSemanticData (I.S_src.torsoHGraph I.t)
      (I.prepStarIn.starInput copy vs bd n (workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0)
        (workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0 + connChipPrepareSpace I.prepStarIn.prep)))
    (hLoopInv : ConnChipStarLoopInv
      (I.prepStarIn.starInput copy vs bd n (workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0)
        (workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0 + connChipPrepareSpace I.prepStarIn.prep)).prepared q)
    (hqi : q.i = (connChipTorsoEdges I.S_src I.t).length)
    (hVA0 : ((I.prepStarIn.starInput copy vs bd n (workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0)
        (workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0 + connChipPrepareSpace I.prepStarIn.prep)).result q).ValidAdh (I.S_src.torsoHGraph I.t))
    (remAfter : ℕ) :
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    let x := I.prepStarIn
    let dstH := workP + 19 + m + 4 * size0
    let starH := dstH + connChipPrepareSpace x.prep
    let curP := starH + x.starSpace
    ConnChipRunFromStarOk w ⟨I.G, I.S_src, I.t, x, copy, vs, bd, n, dstH, starH, q, I.s, I.kB, I.r, remAfter⟩ curP workP := by
  intro m size0 x dstH starH curP
  have hBas := decomp_basic_facts hOk
  have hCLen : x.prep.init.C.length = m := hBas.2.2.1
  have hCLen' : (connChipTorsoEdges I.S_src I.t).length = m := hBas.2.2.1
  have hWB := decompWordBounds_of_ok (w := w) (s := I.s) (kB := I.kB) (r := I.r)
    (m := m) (size0 := size0) (workP := workP) (totalTank := I.totalTank)
    hBas.2.1 hOk.hTankLen hOk.hWorkAddr hOk.h28
  have hPrepSp_le : connChipPrepareSpace x.prep ≤ hgSpace size0 (2 * (m + 1)) (1 + 2 * I.r * (m + 1)) := by
    unfold connChipPrepareSpace hgSpace
    dsimp only [x, ConnChipDecompIn.prepStarIn, m, size0]
    rw [hCLen']
    have := hBas.2.2.2.2.2.2.2.2.2.2.1
    wr_omega
  have hCurPost_le : curP + connChipPostStarSpace I.s I.kB I.r m x.capN x.capE ≤
      workP + connChipDecompMaxSpace I.s I.kB I.r m size0 := by
    unfold connChipDecompMaxSpace
    dsimp only [curP, starH, dstH, x, ConnChipDecompIn.prepStarIn, ConnChipPrepareStarIn.starSpace, m, size0] at hPrepSp_le ⊢
    wr_omega
  have hTankAddr : curP + connChipPostStarSpace I.s I.kB I.r x.prep.init.C.length x.capN x.capE + 2 < 2 ^ w := by
    rw [hCLen]
    have hTL := hOk.hTankLen; have hWA := hOk.hWorkAddr
    dsimp only [curP, starH, dstH, x, ConnChipDecompIn.prepStarIn, m, size0] at hCurPost_le ⊢
    wr_omega
  have hCopyAddrs : (mkHGLayout dstH copy.capV copy.capE copy.capI).FullAddrs w copy := by
    have hsp : dstH + hgSpace copy.capV copy.capE copy.capI < 2 ^ w := by
      have : dstH + hgSpace copy.capV copy.capE copy.capI = starH := by
        dsimp only [starH, connChipPrepareSpace, x, ConnChipDecompIn.prepStarIn]
        rw [hCopyCapV, hCopyCapE, hCopyCapI]
      rw [this]; dsimp only [curP] at hTankAddr; wr_omega
    exact mkHGLayout_fullAddrs rfl rfl rfl hsp
  have hStarAddrs : (mkSBDLayoutG starH x.capN x.capTE x.capA x.capV x.capE x.capI x.gmP).AddrsOk
      ((x.starInput copy vs bd n dstH starH).result q) w := by
    have hgw : x.gmP + x.capVG < 2 ^ w := hOk.hGmW
    have hsp : starH + sbdSpace x.capN x.capTE x.capA x.capV x.capE x.capI 0 < 2 ^ w := by
      change curP < 2 ^ w; wr_omega
    have hCaps0 : ((x.starInput copy vs bd n dstH starH).result q).capN = x.capN ∧
        ((x.starInput copy vs bd n dstH starH).result q).capTE = x.capTE ∧
        ((x.starInput copy vs bd n dstH starH).result q).capA = x.capA ∧
        ((x.starInput copy vs bd n dstH starH).result q).hg.capV = x.capV ∧
        ((x.starInput copy vs bd n dstH starH).result q).hg.capE = x.capE ∧
        ((x.starInput copy vs bd n dstH starH).result q).hg.capI = x.capI ∧
        ((x.starInput copy vs bd n dstH starH).result q).capVG = x.capVG := by
      have hRes := (x.starInput copy vs bd n dstH starH).result_eq hLoopInv
      rw [hRes]
      exact ⟨rfl, rfl, rfl, hLoopInv.2.2.2.2.2.2.1, hLoopInv.2.2.2.2.2.2.2.1,
        hLoopInv.2.2.2.2.2.2.2.2.1, rfl⟩
    unfold sbdSpace hgSpace at hsp
    constructor <;> simp only [mkSBDLayoutG, mkSBDLayout, mkHGLayout, hgSpace, hCaps0.1, hCaps0.2.1,
      hCaps0.2.2.1, hCaps0.2.2.2.1, hCaps0.2.2.2.2.1, hCaps0.2.2.2.2.2.1, hCaps0.2.2.2.2.2.2] <;> wr_omega
  have hCopyInc_le : copy.incNext ≤ 1 + I.r * (x.prep.init.C.length + 1) := by
    have h1 := connChipCopy_initial_inc_bound hOk.hVA_src hOk.ht_deg hBas.2.2.2.2.2.1 hOk.hRank hCopyIncNext
    have : I.r * (connChipTorsoEdges I.S_src I.t).length ≤ I.r * ((connChipTorsoEdges I.S_src I.t).length + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    dsimp only [x, ConnChipDecompIn.prepStarIn]
    wr_omega
  have hCopySz_le : copy.toHGraph.size ≤ size0 := hCopySize ▸ hBas.2.2.2.2.2.2.2.2.1
  refine
    { hVA_src := hOk.hVA_src
      ht_cap := hOk.ht_cap
      ht_act := hOk.ht_act
      ht_deg := hOk.ht_deg
      hks := hOk.hks
      hkB_le_r := hOk.hkB_le_r
      hm3 := hCLen ▸ hBas.2.1
      hG0_edges := hCLen ▸ hBas.2.2.2.2.2.2.2.1
      hG0_rank := hOk.hRank
      hVA0 := hVA0
      hStarData := hStarData
      hLoopInv := hLoopInv
      hqi := hqi
      hCopyV := hCopyV
      hCopyUnbr := hCopyUnbr
      hCopyRank := hCopyRank
      hCopyCapV := hCopyCapV.trans hnEq.symm
      hCopyCapE := hCopyCapE
      hCopyCapI := hCLen ▸ hCopyCapI
      hCopyEdgeNext := hCopyEdgeNext
      hCopyIncNext := hCopyInc_le
      hCopyAddrs := hCopyAddrs
      hStarAddrs := hStarAddrs
      hCaps := by
        dsimp only [x, ConnChipDecompIn.prepStarIn]
        rw [hCLen']
        refine ⟨rfl, rfl, ?_, ?_, le_rfl, ?_⟩
        · unfold connChipDecompCapA; dsimp only [m, size0] at hCopySz_le ⊢; wr_omega
        · unfold connChipDecompCapV
          have h2 : 2 * (3 * (I.s + 1) ^ I.r * I.r) = 2 * (3 * (I.s + 1) ^ I.r) * I.r := by ring
          have hn := hBas.2.2.2.2.2.2.2.2.2.2.1
          rw [hnEq, ← h2]
          dsimp only [m, size0] at hn ⊢; wr_omega
        · unfold connChipDecompCapI
          have h3 : 3 * (3 * (I.s + 1) ^ I.r * I.r) = 3 * (3 * (I.s + 1) ^ I.r) * I.r := by ring
          rw [← h3]
          dsimp only [m, size0] at hCopySz_le ⊢; wr_omega
      hFits := by
        dsimp only [x, ConnChipDecompIn.prepStarIn]
        rw [hCLen']
        refine ⟨hWB.hCapN, hWB.hCapTE, hWB.hCapA, hWB.hCapV, ?_, hWB.hSizeFit, hWB.hTrFit, hWB.hTSumFit, hWB.h17⟩
        have h1 := hWB.hCapI
        unfold connChipDecompCapI at h1
        have h2 : 3 * (3 * (I.s + 1) ^ I.r * I.r) = 3 * (3 * (I.s + 1) ^ I.r) * I.r := by ring
        rw [← h2]; wr_omega
      hGeomAddr := by have := hWB.hPre; wr_omega
      hTankAddr := hTankAddr }

private lemma decomp_prepStar_pre {w : ℕ} {I : ConnChipDecompIn} {workP outResP : ℕ}
    (hOk : ConnChipDecompOk w I workP outResP) :
    let x := I.prepStarIn
    3 ≤ x.prep.init.C.length ∧ x.prep.init.C.length + 1 ≤ x.capN ∧
    x.prep.init.C.length + 2 ≤ x.capTE ∧ x.prep.init.C.length ≤ x.capE ∧
    (I.S_src.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card ≤ x.capV ∧
    I.S_src.hg.capV ≤ x.capVG ∧
    1 + (I.S_src.torsoHGraph I.t).size ≤ x.capI ∧
    1 + (I.S_src.torsoHGraph I.t).size ≤ x.capA ∧
    (I.S_src.torsoHGraph I.t).size ≤ x.vertices.length ∧
    (I.S_src.torsoHGraph I.t).size ≤ x.prep.init.bdOut.length ∧
    (I.S_src.torsoHGraph I.t).size ≤ x.mapped.length ∧
    2 * x.prep.init.C.length + 5 < 2 ^ w ∧
    x.capI + x.capE + 3 < 2 ^ w ∧
    2 * (x.prep.init.C.length + 1) + 2 < 2 ^ w ∧
    (x.prep.init.C.map fun e => (I.S_src.hg.toHGraph.inc e).card).sum +
      I.S_src.hg.toHGraph.lam x.prep.init.C.toFinset + 2 < 2 ^ w ∧
    17 < 2 ^ w := by
  intro x
  have hBas := decomp_basic_facts hOk
  have hWB := decompWordBounds_of_ok (w := w) (s := I.s) (kB := I.kB) (r := I.r)
    (m := I.S_src.nDeg.getD I.t 0) (size0 := I.S_src.nSize.getD I.t 0)
    (workP := workP) (totalTank := I.totalTank)
    hBas.2.1 hOk.hTankLen hOk.hWorkAddr hOk.h28
  have hCLen' : (connChipTorsoEdges I.S_src I.t).length = I.S_src.nDeg.getD I.t 0 := hBas.2.2.1
  have hTorsoSz := hBas.2.2.2.2.2.2.2.2.1
  have hSumLe := hBas.2.2.2.2.2.2.2.2.2.1
  have hnLe := hBas.2.2.2.2.2.2.2.2.2.2.1
  have hLam0 := hBas.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPreW := hWB.hPre
  dsimp only [x, ConnChipDecompIn.prepStarIn]
  rw [hCLen']
  refine ⟨hBas.2.1,
    by unfold connChipDecompCapN; wr_omega,
    by unfold connChipDecompCapTE; wr_omega,
    by unfold connChipDecompCapE; wr_omega,
    by unfold connChipDecompCapV; wr_omega,
    hOk.hCapVG,
    by unfold connChipDecompCapI; wr_omega,
    by unfold connChipDecompCapA; wr_omega,
    by rw [List.length_replicate]; exact hTorsoSz,
    by rw [List.length_replicate]; exact hTorsoSz,
    by rw [List.length_replicate]; exact hTorsoSz,
    hWB.h2m5,
    hWB.hCapI_E,
    by have := hWB.h2m5; wr_omega,
    by wr_omega,
    hWB.h17⟩

/-- Flat wrapper specification for the `prepStarP` call inside `connChipDecompPrep`,
eliminating nested `connChipPrepareNextFrameSpec` / `connChipStarAllocSpec` unfolding during
symbolic execution. -/
private def connChipDecompPrepCallSpec (w : ℕ) : Spec (ConnChipDecompIn × ℕ × ℕ) where
  pre := fun (I, workP, outResP) args =>
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    let x := I.prepStarIn
    let cPtr := workP + 14
    let vOutP := cPtr + m
    let bdOutP := vOutP + size0
    let verticesP := bdOutP + size0
    let mappedP := verticesP + size0
    let outHdr := mappedP + size0
    let singleP := outHdr + 2
    let starHdr := singleP + 1
    let dstHP := workP + 19 + m + 4 * size0
    let postSp := connChipPostStarSpace I.s I.kB I.r m x.capN x.capE
    let remAfter := I.totalTank - (19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp)
    ⌜args = [I.L_src.hgL.descP, I.L_src.nParEdgeP, I.L_src.nEdgeHeadP, I.L_src.hEdgeP,
        I.L_src.hNextP, I.L_src.hTorsoEP, I.L_src.hNodeP, I.t, cPtr, vOutP, bdOutP, outHdr,
        dstHP, I.r, m, singleP, verticesP, mappedP, starHdr,
        connChipDecompCapN m, connChipDecompCapTE m, connChipDecompCapA I.s I.r m size0,
        connChipDecompCapV I.s I.r m size0, connChipDecompCapE I.s I.r m,
        connChipDecompCapI I.s I.r m size0, I.gmP] ∧
      ConnChipDecompOk w I workP outResP⌝ *
    hgAssn I.L_src.hgL I.S_src.hg *
    SBDState.collectAssn I.L_src I.S_src *
    Assn.list I.L_src.hNodeP I.S_src.hNode *
    Assn.list cPtr (List.replicate m 0) *
    Assn.list vOutP (List.replicate size0 0) *
    Assn.list bdOutP (List.replicate size0 0) *
    Assn.list verticesP (List.replicate size0 0) *
    Assn.list mappedP (List.replicate size0 0) *
    (outHdr ↦ 0) * (outHdr + 1 ↦ 0) *
    Assn.list singleP [0] *
    (starHdr ↦ 0) * (starHdr + 1 ↦ 0) *
    Assn.tank dstHP (connChipPrepareSpace x.prep) *
    Assn.tank (dstHP + connChipPrepareSpace x.prep) (x.starSpace + (postSp + remAfter)) *
    Assn.list I.gmP (List.replicate I.capVG 0)
  post := fun (I, workP, _outResP) _args res => ⨆ (copy : HGState) (vs : List ℕ) (bd : List ℕ)
      (n : ℕ) (q : ConnChipStarLoopState),
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    let x := I.prepStarIn
    let dstHP := workP + 19 + m + 4 * size0
    let starHP := dstHP + connChipPrepareSpace x.prep
    let curPP := starHP + x.starSpace
    let postSp := connChipPostStarSpace I.s I.kB I.r m x.capN x.capE
    let remAfter := I.totalTank - (19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp)
    let copyL := mkHGLayout dstHP copy.capV copy.capE copy.capI
    let starL := mkSBDLayoutG starHP x.capN x.capTE x.capA x.capV x.capE x.capI x.gmP
    ⌜res = curPP ∧
      copy.Valid ∧
      dstHP + hgSpace copy.capV copy.capE copy.capI = starHP ∧
      dstHP + hgSpace copy.capV copy.capE copy.capI < 2 ^ w ∧
      ConnChipRunFromStarOk w ⟨I.G, I.S_src, I.t, x, copy, vs, bd, n, dstHP, starHP, q, I.s, I.kB, I.r, remAfter⟩ curPP workP ∧
      curPP + postSp + remAfter = workP + I.totalTank ∧
      curPP + postSp ≤ workP + connChipDecompMaxSpace I.s I.kB I.r m size0⌝ *
    hgAssn I.L_src.hgL I.S_src.hg *
    SBDState.collectAssn I.L_src I.S_src *
    Assn.list I.L_src.hNodeP I.S_src.hNode *
    hgAssn copyL copy *
    sbdAssn starL ((x.starInput copy vs bd n dstHP starHP).result q) *
    Assn.tank curPP (postSp + remAfter)

private lemma decomp_prepStar_to_flat {w : ℕ} {prog : Program} {prepStarP : ℕ}
    (hprep : Meets w prog prepStarP ((connChipPrepareStarSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.1.prep.init.S.hg.toHGraph x.1.prep.init.C +
      2000 * (x.1.prep.init.S.torsoHGraph x.1.prep.init.t).size +
      550 * x.1.prep.init.C.length +
      60 * (x.1.prep.init.S.hg.toHGraph.edgeVerts x.1.prep.init.C.toFinset).card + 6000)) :
    Meets w prog prepStarP ((connChipDecompPrepCallSpec w).withCost fun x _ =>
      4000 * x.1.S_src.nSize.getD x.1.t 0 + 7400) := by
  obtain ⟨body, hbody, htrip⟩ := hprep
  refine ⟨body, hbody, fun ⟨I, workP, outResP⟩ args => ?_⟩
  let m := I.S_src.nDeg.getD I.t 0
  let size0 := I.S_src.nSize.getD I.t 0
  let x := I.prepStarIn
  let cPtr := workP + 14
  let vOutP := cPtr + m
  let bdOutP := vOutP + size0
  let verticesP := bdOutP + size0
  let mappedP := verticesP + size0
  let outHdr := mappedP + size0
  let singleP := outHdr + 2
  let starHdr := singleP + 1
  let dstHP := workP + 19 + m + 4 * size0
  let starHP := dstHP + connChipPrepareSpace x.prep
  let curPP := starHP + x.starSpace
  let postSp := connChipPostStarSpace I.s I.kB I.r m x.capN x.capE
  let remAfter := I.totalTank - (19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp)
  by_cases hPreOK :
      args = [I.L_src.hgL.descP, I.L_src.nParEdgeP, I.L_src.nEdgeHeadP, I.L_src.hEdgeP,
        I.L_src.hNextP, I.L_src.hTorsoEP, I.L_src.hNodeP, I.t, cPtr, vOutP, bdOutP, outHdr,
        dstHP, I.r, m, singleP, verticesP, mappedP, starHdr,
        connChipDecompCapN m, connChipDecompCapTE m, connChipDecompCapA I.s I.r m size0,
        connChipDecompCapV I.s I.r m size0, connChipDecompCapE I.s I.r m,
        connChipDecompCapI I.s I.r m size0, I.gmP] ∧
      ConnChipDecompOk w I workP outResP
  swap
  · intro st ω h hf c hpre
    exfalso
    rcases hpre with ⟨_, _, _, _, _, _, _, _, hpre1⟩
    rcases hpre1 with ⟨_, _, _, _, _, _, _, hpre2, _⟩
    simp only [connChipDecompPrepCallSpec] at hpre2
    iterate 16 (rcases hpre2 with ⟨_, _, _, _, _, _, _, hpre2, _⟩)
    exact hPreOK hpre2.1
  rcases hPreOK with ⟨hargs, hOk⟩
  have hBas := decomp_basic_facts hOk
  have hWB := decompWordBounds_of_ok (w := w) (s := I.s) (kB := I.kB) (r := I.r)
    (m := m) (size0 := size0) (workP := workP) (totalTank := I.totalTank)
    hBas.2.1 hOk.hTankLen hOk.hWorkAddr hOk.h28
  have hCLen : x.prep.init.C.length = m := hBas.2.2.1
  have hCLen' : (connChipTorsoEdges I.S_src I.t).length = m := hBas.2.2.1
  have hPrepSp_le : connChipPrepareSpace x.prep ≤ hgSpace size0 (2 * (m + 1)) (1 + 2 * I.r * (m + 1)) := by
    unfold connChipPrepareSpace hgSpace
    dsimp only [x, ConnChipDecompIn.prepStarIn, m, size0]; rw [hCLen']
    have := hBas.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hUsed_le : 19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp ≤
      connChipDecompMaxSpace I.s I.kB I.r m size0 := by
    unfold connChipDecompMaxSpace
    dsimp only [x, ConnChipDecompIn.prepStarIn, ConnChipPrepareStarIn.starSpace, postSp, m, size0] at hPrepSp_le ⊢
    wr_omega
  have hTankFullW : dstHP + connChipPrepareSpace x.prep + x.starSpace < 2 ^ w := by
    have hTL := hOk.hTankLen; have hWA := hOk.hWorkAddr
    dsimp only [dstHP, m, size0] at hUsed_le ⊢; wr_omega
  have hCopyW : dstHP + connChipPrepareSpace x.prep < 2 ^ w := by wr_omega
  refine (htrip (x, postSp + remAfter) args).conseq (fun regs => ?_) (fun o _ => ?_)
  · -- Precondition implication.
    rw [mul_assoc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [Spec.withCost, connChipDecompPrepCallSpec, mul_assoc]
    refine Assn.pure_mul_le.mpr fun _ => ?_
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16⟩ :=
      decomp_prepStar_pre hOk
    have hAd := hOk.hAddrs_src
    have hPreW : workP + 19 + I.S_src.nDeg.getD I.t 0 + 4 * I.S_src.nSize.getD I.t 0 + 2 < 2 ^ w := hWB.hPre
    have hS_hg := hOk.hVA_src.1.toStructValid.hg_valid
    let cCost : ℕ :=
      1350 * edgeSetWork x.prep.init.S.hg.toHGraph x.prep.init.C +
      2000 * (x.prep.init.S.torsoHGraph x.prep.init.t).size +
      550 * x.prep.init.C.length +
      60 * (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card + 6000
    have hCostLe : cCost ≤ 4000 * size0 + 7400 := by
      have h1 := hBas.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 := hBas.2.2.2.2.2.2.2.2.1
      have h3 := hBas.2.2.2.2.2.2.2.2.2.2.2.1
      have h4 := hBas.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [cCost, x, ConnChipDecompIn.prepStarIn, m, size0] at *; rw [hCLen']; wr_omega
    have hCred : ($ ((4000 * size0 + 7400 : ℕ) : ℤ)) ≤ ($ (cCost : ℤ)) * Assn.gc := by
      intro h c ⟨hh, hc⟩
      subst hh
      refine ⟨Heap.empty, Heap.empty, (cCost : ℤ),
        ((4000 * size0 + 7400 : ℕ) : ℤ) - (cCost : ℤ),
        Heap.disjoint_empty_left _, by ext a; simp [Heap.union, Heap.empty], by wr_omega, ⟨rfl, rfl⟩,
        by change (0 : ℤ) ≤ _; wr_omega⟩
    have hArgs26 : args = [x.prep.init.L.hgL.descP, x.prep.init.L.nParEdgeP, x.prep.init.L.nEdgeHeadP,
        x.prep.init.L.hEdgeP, x.prep.init.L.hNextP, x.prep.init.L.hTorsoEP, x.prep.init.L.hNodeP,
        x.prep.init.t, cPtr, vOutP, bdOutP, outHdr, dstHP, x.prep.init.r, x.prep.init.C.length,
        singleP, verticesP, mappedP, starHdr, x.capN, x.capTE, x.capA, x.capV, x.capE, x.capI, x.gmP] := by
      rw [hargs]; dsimp only [x, ConnChipDecompIn.prepStarIn]; rw [hCLen']
    have hPureOuter :
        args = [x.prep.init.L.hgL.descP, x.prep.init.L.nParEdgeP, x.prep.init.L.nEdgeHeadP,
          x.prep.init.L.hEdgeP, x.prep.init.L.hNextP, x.prep.init.L.hTorsoEP, x.prep.init.L.hNodeP,
          x.prep.init.t, cPtr, vOutP, bdOutP, outHdr, dstHP, x.prep.init.r, x.prep.init.C.length,
          singleP, verticesP, mappedP, starHdr, x.capN, x.capTE, x.capA, x.capV, x.capE, x.capI, x.gmP] ∧
        3 ≤ x.prep.init.C.length ∧ x.prep.init.C.length + 1 ≤ x.capN ∧
        x.prep.init.C.length + 2 ≤ x.capTE ∧ x.prep.init.C.length ≤ x.capE ∧
        (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card ≤ x.capV ∧
        x.prep.init.S.hg.capV ≤ x.capVG ∧
        1 + (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.capI ∧
        1 + (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.capA ∧
        (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.vertices.length ∧
        (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.prep.init.bdOut.length ∧
        (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.mapped.length ∧
        dstHP + connChipPrepareSpace x.prep + x.starSpace < 2 ^ w ∧
        2 * x.prep.init.C.length + 5 < 2 ^ w ∧ x.capI + x.capE + 3 < 2 ^ w ∧
        singleP + 1 < 2 ^ w ∧ verticesP + x.vertices.length < 2 ^ w ∧
        mappedP + x.mapped.length < 2 ^ w ∧ starHdr + 2 < 2 ^ w ∧ x.gmP + x.capVG < 2 ^ w :=
      ⟨hArgs26, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11,
        hTankFullW, hp12, hp13,
        by dsimp only [singleP, outHdr, mappedP, verticesP, bdOutP, vOutP, cPtr, m, size0]; wr_omega,
        by dsimp only [verticesP, bdOutP, vOutP, cPtr, x, ConnChipDecompIn.prepStarIn, m, size0]; rw [List.length_replicate]; wr_omega,
        by dsimp only [mappedP, verticesP, bdOutP, vOutP, cPtr, x, ConnChipDecompIn.prepStarIn, m, size0]; rw [List.length_replicate]; wr_omega,
        by dsimp only [starHdr, singleP, outHdr, mappedP, verticesP, bdOutP, vOutP, cPtr, m, size0]; wr_omega,
        hOk.hGmW⟩
    have hPureInner :
        [x.prep.init.L.hgL.descP, x.prep.init.L.nParEdgeP, x.prep.init.L.nEdgeHeadP,
          x.prep.init.L.hEdgeP, x.prep.init.L.hNextP, x.prep.init.L.hTorsoEP, x.prep.init.L.hNodeP,
          x.prep.init.t, cPtr, vOutP, bdOutP, outHdr, dstHP, x.prep.init.r] =
          [x.prep.init.L.hgL.descP, x.prep.init.L.nParEdgeP, x.prep.init.L.nEdgeHeadP,
          x.prep.init.L.hEdgeP, x.prep.init.L.hNextP, x.prep.init.L.hTorsoEP, x.prep.init.L.hNodeP,
          x.prep.init.t, cPtr, vOutP, bdOutP, outHdr, dstHP, x.prep.init.r] ∧
        x.prep.init.S.Valid x.prep.G ∧ x.prep.init.t < x.prep.init.S.capN ∧
        x.prep.init.S.nActive.getD x.prep.init.t 0 = 1 ∧
        x.prep.init.S.nIsLeaf.getD x.prep.init.t 0 = 0 ∧
        x.prep.init.L.AddrsOk x.prep.init.S w ∧
        x.prep.init.C = connChipTorsoEdges x.prep.init.S x.prep.init.t ∧
        (x.prep.init.S.nodeHalfEdges x.prep.init.t).length ≤ x.prep.A0.length ∧
        x.prep.init.dstCapI = 1 + 2 * x.prep.init.r * (x.prep.init.C.length + 1) ∧
        x.prep.init.C.toFinset = x.prep.init.S.torsoEdgeSet x.prep.init.t ∧
        (x.prep.init.S.torsoHGraph x.prep.init.t).IsUnbreakable x.prep.init.s x.prep.init.k ∧
        (x.prep.init.S.torsoHGraph x.prep.init.t).rank ≤ x.prep.init.r ∧
        x.prep.init.S.hg.Valid ∧ x.prep.init.C.Nodup ∧
        (∀ e ∈ x.prep.init.C, e ∈ x.prep.init.S.hg.toHGraph.edges) ∧
        (x.prep.init.C.map fun e => (x.prep.init.S.hg.toHGraph.inc e).card).sum ≤ x.prep.init.vOut.length ∧
        (x.prep.init.C.map fun e => (x.prep.init.S.hg.toHGraph.inc e).card).sum ≤ x.prep.init.bdOut.length ∧
        1 + (x.prep.init.C.map fun e => (x.prep.init.S.hg.toHGraph.inc e).card).sum +
          x.prep.init.S.hg.toHGraph.lam x.prep.init.C.toFinset ≤ x.prep.init.dstCapI ∧
        2 * (x.prep.init.C.length + 1) + 2 < 2 ^ w ∧
        (x.prep.init.C.map fun e => (x.prep.init.S.hg.toHGraph.inc e).card).sum +
          x.prep.init.S.hg.toHGraph.lam x.prep.init.C.toFinset + 2 < 2 ^ w ∧
        17 < 2 ^ w ∧
        x.prep.init.L.hgL.descP + 13 < 2 ^ w ∧
        x.prep.init.L.hgL.vDegP + x.prep.init.S.hg.capV < 2 ^ w ∧
        x.prep.init.L.hgL.vMarkP + x.prep.init.S.hg.capV < 2 ^ w ∧
        x.prep.init.L.hgL.eIncHeadP + x.prep.init.S.hg.capE < 2 ^ w ∧
        x.prep.init.L.hgL.incVP + x.prep.init.S.hg.capI < 2 ^ w ∧
        x.prep.init.L.hgL.eiNextP + x.prep.init.S.hg.capI < 2 ^ w ∧
        cPtr + x.prep.A0.length < 2 ^ w ∧ vOutP + x.prep.init.vOut.length < 2 ^ w ∧
        bdOutP + x.prep.init.bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        dstHP + hgSpace (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card
          (2 * (x.prep.init.C.length + 1)) x.prep.init.dstCapI < 2 ^ w :=
      ⟨rfl, hOk.hVA_src.1, hOk.ht_cap, hOk.ht_act, hBas.1, hAd, rfl,
        by dsimp only [x, ConnChipDecompIn.prepStarIn]; rw [List.length_replicate]; exact le_of_eq hBas.2.2.2.1,
        by dsimp only [x, ConnChipDecompIn.prepStarIn]; rw [hCLen'],
        hBas.2.2.2.2.2.1, hOk.hUnbr, hOk.hRank, hS_hg, hBas.2.2.2.2.1, hBas.2.2.2.2.2.2.1,
        by dsimp only [x, ConnChipDecompIn.prepStarIn]; rw [List.length_replicate]; exact hBas.2.2.2.2.2.2.2.2.2.1,
        by dsimp only [x, ConnChipDecompIn.prepStarIn]; rw [List.length_replicate]; exact hBas.2.2.2.2.2.2.2.2.2.1,
        hBas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp14, hp15, hp16,
        hAd.hgDescP, hAd.hgVDegP, hAd.hgVMarkP, hAd.hgEIncHeadP, hAd.hgIncVP, hAd.hgEiNextP,
        by dsimp only [cPtr, x, ConnChipDecompIn.prepStarIn, m, size0]; rw [List.length_replicate]; wr_omega,
        by dsimp only [vOutP, cPtr, x, ConnChipDecompIn.prepStarIn, m, size0]; rw [List.length_replicate]; wr_omega,
        by dsimp only [bdOutP, vOutP, cPtr, x, ConnChipDecompIn.prepStarIn, m, size0]; rw [List.length_replicate]; wr_omega,
        by dsimp only [outHdr, mappedP, verticesP, bdOutP, vOutP, cPtr, m, size0]; wr_omega,
        hCopyW⟩
    have hPrePack :
        hgAssn I.L_src.hgL I.S_src.hg *
        (SBDState.collectAssn I.L_src I.S_src *
        (Assn.list I.L_src.hNodeP I.S_src.hNode *
        (Assn.list cPtr (List.replicate m 0) *
        (Assn.list vOutP (List.replicate size0 0) *
        (Assn.list bdOutP (List.replicate size0 0) *
        (Assn.list verticesP (List.replicate size0 0) *
        (Assn.list mappedP (List.replicate size0 0) *
        ((outHdr ↦ 0) * ((outHdr + 1 ↦ 0) *
        (Assn.list singleP [0] *
        ((starHdr ↦ 0) * ((starHdr + 1 ↦ 0) *
        (Assn.tank dstHP (connChipPrepareSpace x.prep) *
        (Assn.tank (dstHP + connChipPrepareSpace x.prep) (x.starSpace + (postSp + remAfter)) *
        Assn.list I.gmP (List.replicate I.capVG 0))))))))))))))) ≤
        (connChipPrepareStarSpec w).pre (x, postSp + remAfter) args := by
      unfold connChipPrepareStarSpec
      dsimp only
      refine Assn.le_iSup_of cPtr (Assn.le_iSup_of vOutP (Assn.le_iSup_of bdOutP
        (Assn.le_iSup_of outHdr (Assn.le_iSup_of dstHP (Assn.le_iSup_of singleP
        (Assn.le_iSup_of verticesP (Assn.le_iSup_of mappedP (Assn.le_iSup_of starHdr
        (Assn.le_iSup_of 0 (Assn.le_iSup_of 0 (Assn.le_iSup_of 0 ?_)))))))))))
      rw [decomp_pure_eq_one hPureOuter, one_mul]
      unfold connChipPrepareNextFrameSpec connChipPrepareNextSpec connChipPrepareTorsoSpec
      dsimp only
      have hGet12 : ([x.prep.init.L.hgL.descP, x.prep.init.L.nParEdgeP, x.prep.init.L.nEdgeHeadP,
          x.prep.init.L.hEdgeP, x.prep.init.L.hNextP, x.prep.init.L.hTorsoEP, x.prep.init.L.hNodeP,
          x.prep.init.t, cPtr, vOutP, bdOutP, outHdr, dstHP, x.prep.init.r].getD 12 0) = dstHP := rfl
      rw [hGet12]
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le
        (Assn.le_iSup_of cPtr (Assn.le_iSup_of vOutP (Assn.le_iSup_of bdOutP
        (Assn.le_iSup_of outHdr (Assn.le_iSup_of 0 (Assn.le_iSup_of 0
        (Assn.le_iSup_of dstHP (Assn.le_iSup_of 0 le_rfl))))))))
        le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      rw [decomp_pure_eq_one hPureInner, one_mul]
      dsimp only [connChipPrepareSpace, x, ConnChipDecompIn.prepStarIn]
      rw [Nat.add_zero]
      exact le_of_eq (by ac_rfl)
    calc _ = (hgAssn I.L_src.hgL I.S_src.hg *
          (SBDState.collectAssn I.L_src I.S_src *
          (Assn.list I.L_src.hNodeP I.S_src.hNode *
          (Assn.list cPtr (List.replicate m 0) *
          (Assn.list vOutP (List.replicate size0 0) *
          (Assn.list bdOutP (List.replicate size0 0) *
          (Assn.list verticesP (List.replicate size0 0) *
          (Assn.list mappedP (List.replicate size0 0) *
          ((outHdr ↦ 0) * ((outHdr + 1 ↦ 0) *
          (Assn.list singleP [0] *
          ((starHdr ↦ 0) * ((starHdr + 1 ↦ 0) *
          (Assn.tank dstHP (connChipPrepareSpace x.prep) *
          (Assn.tank (dstHP + connChipPrepareSpace x.prep) (x.starSpace + (postSp + remAfter)) *
          Assn.list I.gmP (List.replicate I.capVG 0)))))))))))))))) *
          ($ ((4000 * size0 + 7400 : ℕ) : ℤ)) := by
            dsimp only [cPtr, vOutP, bdOutP, verticesP, mappedP, outHdr, singleP, starHdr,
              dstHP, postSp, remAfter, x, m, size0]
            simp only [mul_assoc]
      _ ≤ (connChipPrepareStarSpec w).pre (x, postSp + remAfter) args *
          (($ ((1350 * edgeSetWork x.prep.init.S.hg.toHGraph x.prep.init.C +
            2000 * (x.prep.init.S.torsoHGraph x.prep.init.t).size +
            550 * x.prep.init.C.length +
            60 * (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card + 6000 : ℕ) : ℤ)) * Assn.gc) :=
          Assn.mul_le_mul_of_le hPrePack hCred
      _ = _ := by rw [← mul_assoc]
  · -- Postcondition implication.
    simp only [Spec.withCost, connChipPrepareStarSpec, connChipDecompPrepCallSpec]
    refine iSup_le fun cPtr' => iSup_le fun vOutP' => iSup_le fun bdOutP' =>
      iSup_le fun outHdr' => iSup_le fun dstH' => iSup_le fun singleP' =>
      iSup_le fun verticesP' => iSup_le fun mappedP' => iSup_le fun starHdr' =>
      iSup_le fun copy => iSup_le fun vs => iSup_le fun bd => iSup_le fun n => iSup_le fun bdLen => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hP1 => ?_
    obtain ⟨hArgs1, hCopyV, hCopyUnbr, hCopyRank, hCopySize, _, _, hCopyCapV, hCopyCapE, hCopyCapI,
      hCopyEdgeNext, hCopyIncNext, hnEq, _, hStarData⟩ := hP1
    have hDst'Eq : dstH' = dstHP := by
      have h12 := congrArg (fun ls => ls.getD 12 0) (hargs.symm.trans hArgs1)
      simpa using h12.symm
    subst hDst'Eq
    unfold connChipStarAllocSpec
    simp only [Assn.iSup_mul]
    refine iSup_le fun h' => iSup_le fun edgeP' => iSup_le fun labelP' => iSup_le fun singleP2 =>
      iSup_le fun vP2 => iSup_le fun bP2 => iSup_le fun mapP2 => iSup_le fun hdr2 => iSup_le fun q =>
      iSup_le fun _gmP2 => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hP2 => ?_
    obtain ⟨hArgs2, hResEq, hLoopInv, hqi, _, hVA0⟩ := hP2
    have hStar'Eq : h' = starHP := by
      have h1 := congrArg (fun ls => ls.getD 1 0) hArgs2
      simpa [connChipPrepareStarArgs, starHP] using h1.symm
    subst hStar'Eq
    have hCopySpEq : dstHP + hgSpace copy.capV copy.capE copy.capI = starHP := by
      dsimp only [starHP, connChipPrepareSpace, x, ConnChipDecompIn.prepStarIn]
      rw [hCopyCapV, hCopyCapE, hCopyCapI]
      rfl
    have hCopySpW : dstHP + hgSpace copy.capV copy.capE copy.capI < 2 ^ w := by
      rw [hCopySpEq]; exact hCopyW
    have hRunOk := decomp_post_runOk hOk hCopyV hCopyUnbr hCopyRank hCopySize hCopyCapV
      hCopyCapE hCopyCapI hCopyEdgeNext hCopyIncNext hnEq hStarData hLoopInv hqi hVA0 remAfter
    have hCurSum : curPP + postSp + remAfter = workP + I.totalTank := by
      have hTL := hOk.hTankLen
      dsimp only [curPP, starHP, dstHP, remAfter, m, size0] at hUsed_le ⊢; wr_omega
    have hCurLe : curPP + postSp ≤ workP + connChipDecompMaxSpace I.s I.kB I.r m size0 := by
      dsimp only [curPP, starHP, dstHP]; wr_omega
    have hResCur : o.value = curPP := hResEq
    have hPurePost :
        o.value = curPP ∧ copy.Valid ∧
        dstHP + hgSpace copy.capV copy.capE copy.capI = starHP ∧
        dstHP + hgSpace copy.capV copy.capE copy.capI < 2 ^ w ∧
        ConnChipRunFromStarOk w ⟨I.G, I.S_src, I.t, x, copy, vs, bd, n, dstHP, starHP, q, I.s, I.kB, I.r, remAfter⟩ curPP workP ∧
        curPP + postSp + remAfter = workP + I.totalTank ∧
        curPP + postSp ≤ workP + connChipDecompMaxSpace I.s I.kB I.r m size0 :=
      ⟨hResCur, hCopyV, hCopySpEq, hCopySpW, hRunOk, hCurSum, hCurLe⟩
    refine Assn.le_iSup_of copy (Assn.le_iSup_of vs (Assn.le_iSup_of bd
      (Assn.le_iSup_of n (Assn.le_iSup_of q ?_))))
    rw [decomp_pure_eq_one hPurePost, one_mul]
    have hTrash :
        Assn.list edgeP' (x.starInput copy vs bd n dstHP starHP).edgeLabels *
        Assn.list labelP' (x.starInput copy vs bd n dstHP starHP).vertexLabels *
        Assn.list singleP2 [q.singleton] *
        Assn.list vP2 q.vertices *
        Assn.list bP2 q.boundary *
        Assn.list mapP2 q.mapped *
        (hdr2 ↦ q.vLen) * (hdr2 + 1 ↦ q.bLen) *
        Assn.list (vOutP' + n) (vs.drop n) *
        (outHdr' ↦ n) * (outHdr' + 1 ↦ bdLen) ≤ Assn.gc := by
      refine (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul
        (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul
        (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.noDebt_list _ _) (Assn.noDebt_list _ _))
        (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _))
        (Assn.noDebt_list _ _)) (Assn.noDebt_pointsTo _ _)) (Assn.noDebt_pointsTo _ _))
        (Assn.noDebt_list _ _)) (Assn.noDebt_pointsTo _ _)) (Assn.noDebt_pointsTo _ _)).le_gc
    calc _ = (hgAssn I.L_src.hgL I.S_src.hg * SBDState.collectAssn I.L_src I.S_src *
          Assn.list I.L_src.hNodeP I.S_src.hNode *
          hgAssn (mkHGLayout dstHP copy.capV copy.capE copy.capI) copy *
          sbdAssn (mkSBDLayoutG starHP x.capN x.capTE x.capA x.capV x.capE x.capI x.gmP)
            ((x.starInput copy vs bd n dstHP starHP).result q) *
          Assn.tank curPP (postSp + remAfter)) *
          (Assn.list edgeP' (x.starInput copy vs bd n dstHP starHP).edgeLabels *
           Assn.list labelP' (x.starInput copy vs bd n dstHP starHP).vertexLabels *
           Assn.list singleP2 [q.singleton] *
           Assn.list vP2 q.vertices *
           Assn.list bP2 q.boundary *
           Assn.list mapP2 q.mapped *
           (hdr2 ↦ q.vLen) * (hdr2 + 1 ↦ q.bLen) *
           Assn.list (vOutP' + n) (vs.drop n) *
           (outHdr' ↦ n) * (outHdr' + 1 ↦ bdLen)) := by
            dsimp only [ConnChipPrepareStarIn.starInput, ConnChipPrepareStarIn.fresh, emptySBDState,
              x, ConnChipDecompIn.prepStarIn, ConnChipPrepareStarIn.starSpace, curPP, starHP]
            ac_rfl
      _ ≤ (hgAssn I.L_src.hgL I.S_src.hg * SBDState.collectAssn I.L_src I.S_src *
          Assn.list I.L_src.hNodeP I.S_src.hNode *
          hgAssn (mkHGLayout dstHP copy.capV copy.capE copy.capI) copy *
          sbdAssn (mkSBDLayoutG starHP x.capN x.capTE x.capA x.capV x.capE x.capI x.gmP)
            ((x.starInput copy vs bd n dstHP starHP).result q) *
          Assn.tank curPP (postSp + remAfter)) * Assn.gc :=
            Assn.mul_le_mul_of_le le_rfl hTrash
      _ = _ := by
            dsimp only [dstHP, starHP, curPP, postSp, remAfter, x, m, size0]
            simp only [mul_assoc]

theorem connChipDecompPrep_meets {w : ℕ} {prog : Program} {f prepStarP hgEndP : ℕ}
    (hp : prog.procs[f]? = some (connChipDecompPrep prepStarP hgEndP))
    (hprep : Meets w prog prepStarP ((connChipPrepareStarSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.1.prep.init.S.hg.toHGraph x.1.prep.init.C +
      2000 * (x.1.prep.init.S.torsoHGraph x.1.prep.init.t).size +
      550 * x.1.prep.init.C.length +
      60 * (x.1.prep.init.S.hg.toHGraph.edgeVerts x.1.prep.init.C.toFinset).card + 6000))
    (hEnd : Meets w prog hgEndP ((connChipHGEndStoreSpec w).withCost fun _ _ => 40)) :
    Meets w prog f ((connChipDecompPrepSpec w).withCost fun x _ =>
      4000 * x.1.S_src.nSize.getD x.1.t 0 + 7700) := by
  have hprepFlat := decomp_prepStar_to_flat hprep
  sep_enter ⟨I, workP, outResP⟩ with hOk
  let m := I.S_src.nDeg.getD I.t 0
  let size0 := I.S_src.nSize.getD I.t 0
  let x := I.prepStarIn
  let dstHP := workP + 19 + m + 4 * size0
  let starHP := dstHP + connChipPrepareSpace x.prep
  let curPP := starHP + x.starSpace
  let postSp := connChipPostStarSpace I.s I.kB I.r m x.capN x.capE
  have hBas := decomp_basic_facts hOk
  have hWB := decompWordBounds_of_ok (w := w) (s := I.s) (kB := I.kB) (r := I.r)
    (m := m) (size0 := size0) (workP := workP) (totalTank := I.totalTank)
    hBas.2.1 hOk.hTankLen hOk.hWorkAddr hOk.h28
  have hCLen' : (connChipTorsoEdges I.S_src I.t).length = m := hBas.2.2.1
  have hPrepSp_le : connChipPrepareSpace x.prep ≤ hgSpace size0 (2 * (m + 1)) (1 + 2 * I.r * (m + 1)) := by
    unfold connChipPrepareSpace hgSpace
    dsimp only [x, ConnChipDecompIn.prepStarIn, m, size0]; rw [hCLen']
    have := hBas.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hUsed_le : 19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp ≤
      connChipDecompMaxSpace I.s I.kB I.r m size0 := by
    unfold connChipDecompMaxSpace
    dsimp only [x, ConnChipDecompIn.prepStarIn, ConnChipPrepareStarIn.starSpace, postSp, m, size0] at hPrepSp_le ⊢
    wr_omega
  let remAfter := I.totalTank - (19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp)
  have hTankSplit : I.totalTank - 14 =
      m + 4 * size0 + 5 + (connChipPrepareSpace x.prep + (x.starSpace + (postSp + remAfter))) := by
    have hTL := hOk.hTankLen; dsimp only [m, size0] at hUsed_le; wr_omega
  have hTankPre : Assn.tank (workP + 14) (I.totalTank - 14) =
      Assn.tank (workP + 14) (m + 4 * size0 + 5 + (connChipPrepareSpace x.prep + (x.starSpace + (postSp + remAfter)))) := by
    rw [hTankSplit]
  sep_apply hTankPre
  sep_apply carveDecompPreBuffers workP m size0 (connChipPrepareSpace x.prep + (x.starSpace + (postSp + remAfter)))
  sep_apply tank_split_add dstHP (connChipPrepareSpace x.prep) (x.starSpace + (postSp + remAfter))
  sep_apply sbdAssn_split_prepareStar I.L_src I.S_src
  sep_apply sbdPrepFrameBox_split_desc I.L_src I.S_src
  sep_apply list_9_open (workP + 5) I.S_src.vNext m size0
    (connChipDecompCapN m) (connChipDecompCapTE m)
    (connChipDecompCapA I.s I.r m size0) (connChipDecompCapV I.s I.r m size0)
    (connChipDecompCapE I.s I.r m) (connChipDecompCapI I.s I.r m size0)
  have hDescLen : I.L_src.descList.length = 23 := rfl
  have hDescW : I.L_src.descP + I.L_src.descList.length < 2 ^ w := hOk.hAddrs_src.descP
  have hPreW := hWB.hPre
  -- Read 7 source pointers.
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  change hgDescP = I.L_src.hgL.descP at hhgDescP; rcases hhgDescP with rfl
  change nParEdgeP = I.L_src.nParEdgeP at hnParEdgeP; rcases hnParEdgeP with rfl
  change nEdgeHeadP = I.L_src.nEdgeHeadP at hnEdgeHeadP; rcases hnEdgeHeadP with rfl
  change hNodeP = I.L_src.hNodeP at hhNodeP; rcases hhNodeP with rfl
  change hEdgeP = I.L_src.hEdgeP at hhEdgeP; rcases hhEdgeP with rfl
  change hNextP = I.L_src.hNextP at hhNextP; rcases hhNextP with rfl
  change hTorsoEP = I.L_src.hTorsoEP at hhTorsoEP; rcases hhTorsoEP with rfl
  -- Read 8 words from `workP[6..13]`.
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Compute 9 addresses `cPtr..dstH`.
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Call `prepStarP` via the flat wrapper `hprepFlat`!
  sep_step from (I, workP, outResP) with hCopyV hCopySpEq hCopySpW hRunOk hCurSum hCurLe
  -- Reassemble `sbdAssn I.L_src I.S_src`.
  sep_apply (sbdPrepFrameBox_split_desc I.L_src I.S_src).symm
  sep_apply (sbdAssn_split_prepareStar I.L_src I.S_src).symm
  -- Call `hgEndP(dstHP)` to recover `starHP` at run time!
  sep_step from (dstHP, copy)
  have hStarEq : starH = starHP := hstarH.trans hCopySpEq
  subst starH
  subst hcurP
  -- Store `dstHP`, `starHP`, `curPP` into `workP[7, 9, 10]`.
  sep_step; sep_step; sep_step
  sep_apply (list_9_open (workP + 5) I.S_src.vNext m dstHP
    (connChipDecompCapN m) starHP curPP (connChipDecompCapV I.s I.r m size0)
    (connChipDecompCapE I.s I.r m) (connChipDecompCapI I.s I.r m size0)).symm
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  dsimp only [Spec.withCost, connChipDecompPrepSpec, Expr.size, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of copy (Assn.le_iSup_of vs (Assn.le_iSup_of bd
    (Assn.le_iSup_of n (Assn.le_iSup_of q le_rfl))))) le_rfl)
  rw [decomp_pure_eq_one ⟨rfl, rfl, hRunOk, hCurSum, hCurLe⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm ($ _)]
  refine Assn.mul_le_mul_of_le (le_of_eq (by dsimp only [dstHP, starHP, curPP, postSp, remAfter, x, m, size0]; ac_rfl))
    (Assn.credits_le_gc (by wr_omega))


/-! ## Main Lemma 11.4 procedure: `connChipDecomp` -/

/-- **Korhonen, Lemma 11.4 (`lem:algfromunbrtotangunbr`)**: given a stored superbranch
decomposition at `srcDescP`, an active internal node `t`, parameters `(s, kB, r)`, the address
`gmP` of a shared array of `capVG` zero words, a zeroed workspace tank at `workP`, and a 2-word
output pair at `outResP`, compute a valid stored superbranch decomposition of `torso(t)` at `starH`
whose internal torsos are `(kB + 1)`-tangle-unbreakable and whose internal separations are doubly
well-linked of order `≤ max kB r`, writing `outResP[0] := starH` and `outResP[1] := nextWorkP`.
The new store uses the shared array as its `gMark` array (`mkSBDLayoutG`). -/
wram_def connChipDecomp (metaP prepP runStarP : ℕ)
    (srcDescP, t, s, kB, r, gmP, workP, outResP) {
  z := metaP(srcDescP, t, s, kB, r, workP)
  z := prepP(srcDescP, t, r, gmP, workP)
  srcVNext := mem[workP + 5]
  m := mem[workP + 6]
  dstH := mem[workP + 7]
  capN := mem[workP + 8]
  starH := mem[workP + 9]
  curP := mem[workP + 10]
  capE := mem[workP + 12]
  nextWorkP := runStarP(dstH, starH, curP, workP, m, s, kB, r, capN, capE, srcVNext)
  mem[outResP] := starH
  mem[outResP + 1] := nextWorkP
  return 0
}

/-- Specification of **Korhonen, Lemma 11.4 (`lem:algfromunbrtotangunbr`)**. -/
def connChipDecompSpec (w : ℕ) : Spec ConnChipDecompIn where
  pre := fun I args => ⨆ (workP : ℕ) (outResP : ℕ) (o0 : ℕ) (o1 : ℕ),
    ⌜args = [I.L_src.descP, I.t, I.s, I.kB, I.r, I.gmP, workP, outResP] ∧
      ConnChipDecompOk w I workP outResP⌝ *
    sbdAssn I.L_src I.S_src *
    Assn.tank workP I.totalTank *
    (outResP ↦ o0) * (outResP + 1 ↦ o1) *
    Assn.list I.gmP (List.replicate I.capVG 0)
  post := fun I args res => ⨆ (workP : ℕ) (outResP : ℕ) (starH : ℕ) (nextWorkP : ℕ) (rem' : ℕ) (S' : SBDState),
    let m := I.S_src.nDeg.getD I.t 0
    let size0 := I.S_src.nSize.getD I.t 0
    let capN := connChipDecompCapN m
    let capTE := connChipDecompCapTE m
    let capA := connChipDecompCapA I.s I.r m size0
    let capV := connChipDecompCapV I.s I.r m size0
    let capE := connChipDecompCapE I.s I.r m
    let capI := connChipDecompCapI I.s I.r m size0
    let starL := mkSBDLayoutG starH capN capTE capA capV capE capI I.gmP
    ⌜args = [I.L_src.descP, I.t, I.s, I.kB, I.r, I.gmP, workP, outResP] ∧ res = 0 ∧
      nextWorkP + rem' = workP + I.totalTank ∧
      nextWorkP ≤ workP + connChipDecompMaxSpace I.s I.kB I.r m size0 ∧
      (∃ (hVA' : S'.ValidAdh (I.S_src.torsoHGraph I.t)),
        (∀ u : S'.ActiveNode, 2 ≤ S'.activeTree.degree u →
          (hVA'.1.toSBD.torso u).IsTangleUnbreakable (I.kB + 1)) ∧
        S'.AllIntSepDWL (I.S_src.torsoHGraph I.t) hVA'.1 (max I.kB I.r) ∧
        hVA'.1.toSBD.adhSize ≤ max I.kB I.r) ∧
      (∀ i < S'.vNext, S'.vGlob.getD i 0 < I.S_src.vNext) ∧
      S'.nodeNext ≤ 2 * m + 1 ∧
      S'.teNext ≤ 2 * m + 1 ∧
      S'.vNext ≤ capV ∧
      S'.adhNext ≤ capA ∧
      S'.hg.edgeNext ≤ capE ∧
      S'.hg.incNext ≤ capI ∧
      starL.AddrsOk S' w ∧
      S'.capVG = I.capVG⌝ *
    sbdAssn I.L_src I.S_src *
    sbdAssn starL S' *
    Assn.tank nextWorkP rem' *
    (outResP ↦ starH) * (outResP + 1 ↦ nextWorkP)

/-- **Korhonen, Lemma 11.4 (`lem:algfromunbrtotangunbr`)**: exact correctness and step cost of
`connChipDecomp`. -/
theorem connChipDecomp_meets {w : ℕ} {prog : Program} {f metaP prepP runStarP : ℕ}
    (hp : prog.procs[f]? = some (connChipDecomp metaP prepP runStarP))
    (hmeta : Meets w prog metaP ((connChipDecompMetaSpec w).withCost fun x _ =>
      20 * x.1.r + 80 * x.1.kB + 750))
    (hprep : Meets w prog prepP ((connChipDecompPrepSpec w).withCost fun x _ =>
      4000 * x.1.S_src.nSize.getD x.1.t 0 + 7700))
    (hrun : Meets w prog runStarP ((connChipRunFromStarSpec w).withCost fun x _ =>
      connChipRunFromStarCost x.s x.kB x.r x.x.prep.init.C.length x.x.capV)) :
    Meets w prog f ((connChipDecompSpec w).withCost fun I _ =>
      connChipDecompCost I.s I.kB I.r (I.S_src.nDeg.getD I.t 0) (I.S_src.nSize.getD I.t 0)) := by
  sep_enter I with hOk
  let m := I.S_src.nDeg.getD I.t 0
  let size0 := I.S_src.nSize.getD I.t 0
  have hTank14 : 14 ≤ I.totalTank := by
    have := hOk.hTankLen; unfold connChipDecompMaxSpace at this; dsimp only at this; wr_omega
  have hSplit14 : Assn.tank workP I.totalTank ≤
      Assn.list workP (List.replicate 14 0) * Assn.tank (workP + 14) (I.totalTank - 14) * Assn.gc := by
    have hEq : I.totalTank = 14 + (I.totalTank - 14) := by wr_omega
    conv_lhs => rw [hEq]
    exact tank_split_list workP 14 (I.totalTank - 14)
  sep_apply hSplit14
  -- Step 1: Call `metaP`.
  sep_step from (I, workP, outResP)
  -- Step 2: Call `prepP`.
  sep_step from (I, workP, outResP) with hRunOk hCurSum hCurLe
  -- Step 3: Open `workP[5..13]`, read the 7 arguments, discard `workP[5..13]`.
  let x := I.prepStarIn
  let dstH := workP + 19 + m + 4 * size0
  let starH := dstH + connChipPrepareSpace x.prep
  let curP := starH + x.starSpace
  let postSp := connChipPostStarSpace I.s I.kB I.r m x.capN x.capE
  let remAfter := I.totalTank - (19 + m + 4 * size0 + connChipPrepareSpace x.prep + x.starSpace + postSp)
  have hW14 : workP + 14 < 2 ^ w := by have := hOk.hWorkAddr; wr_omega
  sep_apply list_9_open (workP + 5) I.S_src.vNext m dstH
    (connChipDecompCapN m) starH curP (connChipDecompCapV I.s I.r m size0)
    (connChipDecompCapE I.s I.r m) (connChipDecompCapI I.s I.r m size0)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (Assn.noDebt_pointsTo (workP + 5) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 6) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 7) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 8) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 9) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 10) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 11) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 12) _).le_gc
  sep_apply (Assn.noDebt_pointsTo (workP + 13) _).le_gc
  -- Step 4: Call `runStarP`.
  have hBas := decomp_basic_facts hOk
  have hCLen : x.prep.init.C.length = m := hBas.2.2.1
  let Irun : ConnChipRunFromStarIn :=
    ⟨I.G, I.S_src, I.t, x, copy, vs, bd, n, dstH, starH, q, I.s, I.kB, I.r, remAfter⟩
  have hOutAddr := hOk.hOutAddr
  have hTankEnt : Assn.tank curP (postSp + remAfter) ≤
      Assn.tank curP (connChipPostStarSpace Irun.s Irun.kB Irun.r Irun.x.prep.init.C.length
        Irun.x.capN Irun.x.capE + Irun.rem) := by
    dsimp only [Irun, postSp]; rw [hCLen]
  sep_apply hTankEnt
  have hCLenSymm : m = Irun.x.prep.init.C.length := hCLen.symm
  have hcapE_eq : capE = Irun.x.capE := hcapE
  sep_step from Irun with _ _ _ _ hFinStruct hVGlob hNodeFin hTeFin hVNextFin hAdhFin hEdgeFin hIncFin hAdFin
    hCapVGFin
  have hNextEq : nextWorkP = curP + postSp := by
    rw [hnextWorkP]; dsimp only [Irun, postSp]; rw [hCLen]
  rw [hCLen] at hNodeFin hTeFin
  have hTankFin : Assn.tank (curP + connChipPostStarSpace Irun.s Irun.kB Irun.r
      Irun.x.prep.init.C.length Irun.x.capN Irun.x.capE) Irun.rem ≤
      Assn.tank nextWorkP remAfter := by
    rw [← hnextWorkP]
  have hStarSEnt : sbdAssn (mkSBDLayoutG Irun.starH Irun.x.capN Irun.x.capTE Irun.x.capA
      Irun.x.capV Irun.x.capE Irun.x.capI Irun.x.gmP) S' ≤
      sbdAssn (mkSBDLayoutG starH (connChipDecompCapN m) (connChipDecompCapTE m)
        (connChipDecompCapA I.s I.r m size0) (connChipDecompCapV I.s I.r m size0)
        (connChipDecompCapE I.s I.r m) (connChipDecompCapI I.s I.r m size0) I.gmP) S' := le_rfl
  sep_apply hTankFin
  sep_apply hStarSEnt
  have hPostSum : nextWorkP + remAfter = workP + I.totalTank := by rw [hNextEq]; exact hCurSum
  have hPostLe : nextWorkP ≤ workP + connChipDecompMaxSpace I.s I.kB I.r m size0 := by
    rw [hNextEq]; exact hCurLe
  -- Step 5: Write `outResP[0..1]` and return `0`.
  sep_step; sep_step
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  dsimp only [Spec.withCost, connChipDecompSpec, Expr.size, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of workP (Assn.le_iSup_of outResP (Assn.le_iSup_of starH
    (Assn.le_iSup_of nextWorkP (Assn.le_iSup_of remAfter (Assn.le_iSup_of S' le_rfl)))))) le_rfl)
  rw [decomp_pure_eq_one ⟨rfl, rfl, hPostSum, hPostLe, hFinStruct, hVGlob,
    hNodeFin, hTeFin, hVNextFin, hAdhFin, hEdgeFin, hIncFin, hAdFin, hCapVGFin⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm ($ _)]
  refine Assn.mul_le_mul_of_le (le_of_eq (by dsimp only [m, size0]; ac_rfl))
    (Assn.credits_le_gc ?_)
  unfold connChipDecompCost
  dsimp only [Irun, x, ConnChipDecompIn.prepStarIn]
  have hCLen' : (connChipTorsoEdges I.S_src I.t).length = I.S_src.nDeg.getD I.t 0 := hBas.2.2.1
  rw [hCLen']
  wr_omega

/-! ## Korhonen's asymptotic bounds for Lemma 11.4 -/

/-- Dummy `ConnChipSeedIn` with `I = [0], X = [], p = 3` so we can reuse `connChipSeedCost_le_power`
and `connChipSeedCost_le_torso` directly. -/
private def dummySeedIn (s kB r : ℕ) : ConnChipSeedIn where
  enum :=
    { L := mkHGLayout 0 0 0 0, S := emptyHGState 0 0 0, I := [0], X := [],
      s := s, kB := kB, r := r, p := 3,
      irest := [], xrest := [], vOut := [], bdOut := [], cb := [],
      mb := [], qb := [], orest := [] }
  seed := 0
  B := 0
  W := 0
  pairDst := []

/-- For `s ≥ 2`, `connChipSeedCostBound s kB r ≤ 19000000 * s ^ (18 * (kB + 1 + r))`. -/
lemma connChipSeedCostBound_le_power {s kB r : ℕ} (hs : 2 ≤ s) :
    connChipSeedCostBound s kB r ≤ 19000000 * s ^ (18 * (kB + 1 + r)) :=
  connChipSeedCost_le_power (x := dummySeedIn s kB r) rfl rfl rfl hs

/-- For `kB + 1 ≤ s` and `r ≤ 2 * (kB + 1)` (including `s = 1, kB = 0, r ≤ 2`),
`connChipSeedCostBound s kB r ≤ 1000000000 * s ^ (54 * (kB + 1))`. -/
lemma connChipSeedCostBound_le_torso {s kB r : ℕ} (hks : kB + 1 ≤ s) (hr : r ≤ 2 * (kB + 1)) :
    connChipSeedCostBound s kB r ≤ 1000000000 * s ^ (54 * (kB + 1)) :=
  connChipSeedCost_le_torso (x := dummySeedIn s kB r) rfl rfl rfl hks hr

/-- **Korhonen, Lemma 11.4 running time (`s ≥ 2`)**:
`connChipDecompCost s kB r m size0 ≤ 200000000 * s ^ (22 * (kB + 1 + r)) * (size0 + 1)`. -/
theorem connChipDecompCost_le_power {s kB r m size0 : ℕ}
    (hs : 2 ≤ s) (hks : kB + 1 ≤ s) (hm : m ≤ size0) :
    connChipDecompCost s kB r m size0 ≤ 200000000 * s ^ (22 * (kB + 1 + r)) * (size0 + 1) := by
  let P1 := s ^ (18 * (kB + 1 + r))
  let P2 := s ^ (2 * r)
  let P3 := s ^ (3 * r)
  let P4 := s ^ (22 * (kB + 1 + r))
  have hP1 : 1 ≤ P1 := Nat.one_le_pow _ _ (by wr_omega)
  have hP2 : 1 ≤ P2 := Nat.one_le_pow _ _ (by wr_omega)
  have hP3 : 1 ≤ P3 := Nat.one_le_pow _ _ (by wr_omega)
  have hP4 : 1 ≤ P4 := Nat.one_le_pow _ _ (by wr_omega)
  have hbase : s + 1 ≤ s ^ 2 := by wr_nlinarith only [hs]
  have hT_le : 3 * (s + 1) ^ r ≤ 3 * P2 := by
    have : (s + 1) ^ r ≤ (s ^ 2) ^ r := Nat.pow_le_pow_left hbase r
    rw [← pow_mul] at this
    exact Nat.mul_le_mul_left 3 this
  have hr1 : r + 1 ≤ s ^ r :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hs r)
  have hTr1 : 3 * (s + 1) ^ r * (r + 1) ≤ 3 * P3 := by
    calc 3 * (s + 1) ^ r * (r + 1) ≤ 3 * P2 * s ^ r := Nat.mul_le_mul hT_le hr1
      _ = 3 * (s ^ (2 * r) * s ^ r) := by dsimp only [P2]; ring
      _ = 3 * s ^ (2 * r + r) := by rw [← pow_add]
      _ = 3 * P3 := by congr 2; wr_omega
  have hP3_le_P1 : P3 ≤ P1 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hP2_P1 : P2 * P1 ≤ P4 := by
    dsimp only [P1, P2, P4]; rw [← pow_add]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hP1_le_P4 : P1 ≤ P4 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hP3_le_P4 : P3 ≤ P4 := hP3_le_P1.trans hP1_le_P4
  have hSeed := connChipSeedCostBound_le_power (kB := kB) (r := r) hs
  have hInner : connChipSeedCostBound s kB r +
      4000 * (3 * (s + 1) ^ r * (r + 1) + 1) + 7000 + 1200 + 25 ≤ 19030000 * P1 := by
    have : 4000 * (3 * (s + 1) ^ r * (r + 1) + 1) ≤ 16000 * P1 := by
      have : 3 * (s + 1) ^ r * (r + 1) + 1 ≤ 4 * P1 := by wr_omega
      wr_omega
    wr_omega
  have hOuter : (3 * (s + 1) ^ r + 4) * m + 1 ≤ 8 * P2 * (size0 + 1) := by
    have h1 : 3 * (s + 1) ^ r + 4 ≤ 7 * P2 := by wr_omega
    have h2 : (3 * (s + 1) ^ r + 4) * m ≤ 7 * P2 * size0 := Nat.mul_le_mul h1 hm
    have h3 : 7 * P2 * size0 + 1 ≤ 8 * P2 * (size0 + 1) := by wr_nlinarith only [hP2]
    wr_omega
  have hLoop : ((3 * (s + 1) ^ r + 4) * m + 1) *
      (connChipSeedCostBound s kB r + 4000 * (3 * (s + 1) ^ r * (r + 1) + 1) + 7000 + 1200 + 25) ≤
      152240000 * P4 * (size0 + 1) := by
    calc _ ≤ (8 * P2 * (size0 + 1)) * (19030000 * P1) := Nat.mul_le_mul hOuter hInner
      _ = 152240000 * (P2 * P1) * (size0 + 1) := by ring
      _ ≤ 152240000 * P4 * (size0 + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP2_P1)
  have hCapV : connChipDecompCapV s r m size0 ≤ 7 * P3 * (size0 + 1) := by
    unfold connChipDecompCapV
    have h1 : 2 * (3 * (s + 1) ^ r * r) ≤ 6 * P3 := by
      have : 3 * (s + 1) ^ r * r ≤ 3 * (s + 1) ^ r * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      wr_omega
    have h2 : m * (2 * (3 * (s + 1) ^ r * r)) ≤ size0 * (6 * P3) := Nat.mul_le_mul hm h1
    wr_nlinarith only [h2, hP3]
  have hk_le : kB ≤ P4 := by
    have : kB ≤ s := by wr_omega
    have : s ≤ s ^ (22 * (kB + 1 + r)) := Nat.le_self_pow (by wr_omega) s
    wr_omega
  have hr_le : r ≤ P4 := by
    have : r ≤ P3 := by have : r ≤ r + 1 := Nat.le_succ _; exact this.trans (hr1.trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))
    exact this.trans hP3_le_P4
  unfold connChipDecompCost connChipRunFromStarCost
  dsimp only
  have hTail : (20 * r + 80 * kB + 750) + (4000 * size0 + 7700) +
      (200 * m + 45 * connChipDecompCapV s r m size0 + 950) + 120 ≤
      20000 * P4 * (size0 + 1) := by
    have h45 : 45 * connChipDecompCapV s r m size0 ≤ 315 * P4 * (size0 + 1) := by
      calc 45 * connChipDecompCapV s r m size0 ≤ 45 * (7 * P3 * (size0 + 1)) := Nat.mul_le_mul_left 45 hCapV
        _ = 315 * P3 * (size0 + 1) := by ring
        _ ≤ 315 * P4 * (size0 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 315 hP3_le_P4)
    wr_nlinarith only [h45, hk_le, hr_le, hm, hP4]
  dsimp only [P4] at hLoop hTail
  wr_linarith only [hLoop, hTail]

/-- **Korhonen, Lemma 11.4 running time for Main Lemma 4.5 torsos (`kB + 1 ≤ s`, `r ≤ 2 * (kB + 1)`)**:
`connChipDecompCost s kB r m size0 ≤ 100000000000 * s ^ (66 * (kB + 1)) * (size0 + 1)`,
including the unit-base case `s = 1, kB = 0, r ≤ 2`. -/
theorem connChipDecompCost_le_torso {s kB r m size0 : ℕ}
    (hks : kB + 1 ≤ s) (hr : r ≤ 2 * (kB + 1)) (hm : m ≤ size0) :
    connChipDecompCost s kB r m size0 ≤ 100000000000 * s ^ (66 * (kB + 1)) * (size0 + 1) := by
  by_cases hs : s = 1
  · have hk : kB = 0 := by wr_omega
    subst hs; subst hk
    have hT_le : 3 * (1 + 1) ^ r ≤ 12 := by
      have : (1 + 1 : ℕ) ^ r ≤ 2 ^ 2 := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hr
      wr_omega
    have hSeed : connChipSeedCostBound 1 0 r ≤ 1000000000 := by
      simpa using connChipSeedCostBound_le_torso (s := 1) (kB := 0) (r := r) (by wr_omega) (by wr_omega)
    have hCapV : connChipDecompCapV 1 r m size0 ≤ size0 + 48 * size0 := by
      unfold connChipDecompCapV
      have h1 : 2 * (3 * (1 + 1) ^ r * r) ≤ 48 := by wr_nlinarith only [hT_le, hr]
      have h2 := Nat.mul_le_mul hm h1
      wr_omega
    unfold connChipDecompCost connChipRunFromStarCost
    dsimp only
    simp only [one_pow, Nat.mul_one]
    have hInner : connChipSeedCostBound 1 0 r + 4000 * (3 * (1 + 1) ^ r * (r + 1) + 1) + 7000 + 1200 + 25 ≤
        1000200000 := by
      have : 3 * (1 + 1) ^ r * (r + 1) ≤ 36 := by wr_nlinarith only [hT_le, hr]
      wr_omega
    have hOuter : (3 * (1 + 1) ^ r + 4) * m + 1 ≤ 17 * (size0 + 1) := by
      have : (3 * (1 + 1) ^ r + 4) * m ≤ 16 * size0 := Nat.mul_le_mul (by wr_omega) hm
      wr_omega
    have hLoop := Nat.mul_le_mul hOuter hInner
    wr_nlinarith only [hLoop, hCapV, hm, hr]
  · have hs2 : 2 ≤ s := by wr_omega
    have h1 := connChipDecompCost_le_power (r := r) hs2 hks hm
    have hpow : s ^ (22 * (kB + 1 + r)) ≤ s ^ (66 * (kB + 1)) :=
      Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    calc connChipDecompCost s kB r m size0
        ≤ 200000000 * s ^ (22 * (kB + 1 + r)) * (size0 + 1) := h1
      _ ≤ 100000000000 * s ^ (66 * (kB + 1)) * (size0 + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hpow)

end MinorDecomp
