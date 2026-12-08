module

public import MinorDecomp.Dyn.WramRefineGraftModChain5

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The lengths of the work arrays of the graft

At the end, the graft gives its scratch back as one block. Each buffer of the scratch then has
to hold a list of `bufLen` words. A buffer that a phase writes holds the output of a model of
that phase, so we need the length of that output. This file proves these lengths.

Most models change their arrays only by `List.set`, so they keep the lengths. Two need more
care. The trees of the units (Phase 2) write the rows of `xBag` with `flatSetRow`, which keeps
the length only when the row has `B` entries; this holds at each step by the facts of the step
(`refGraftBuildOneNodeModel_step_props`). The weighted trees (Phase 3) clear the first
`⌈log₂ k⌉ + 1` counts of the buckets, which keeps the length when the array of the counts is
long enough.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## The chains of Phase 2 -/

/-- One bag of the chains keeps the length of the array of the last nodes. -/
lemma refGraftMod_cnBag_last_len (t : ℕ) (bagRow inX mapV compId : List ℕ) :
    ∀ (j : ℕ) (st : RefGraftCNState),
      (refGraftCollectCNBagModel t bagRow inX mapV compId j st).2.2.2.1.length =
        st.2.2.2.1.length
  | 0, _ => rfl
  | j + 1, st => by
    have ih := refGraftMod_cnBag_last_len t bagRow inX mapV compId j st
    simp only [refGraftCollectCNBagModel]
    split_ifs <;> simp [ih]

/-- The chains keep the length of the array of the last nodes. -/
lemma refGraftMod_cnLoop_last_len (B : ℕ) (expOrd bagLen bagFlat inX mapV compId : List ℕ) :
    ∀ (k : ℕ) (st : RefGraftCNState),
      (refGraftCollectCNLoop B expOrd bagLen bagFlat inX mapV compId k st).2.2.2.1.length =
        st.2.2.2.1.length
  | 0, _ => rfl
  | k + 1, st => by
    simp only [refGraftCollectCNLoop]
    rw [refGraftMod_cnBag_last_len, refGraftMod_cnLoop_last_len]

/-! ## The trees of the units of Phase 2 -/

/-- One node of a tree keeps the lengths of `xBagLen` and `xBag`, under the facts of the step. -/
lemma refGraftMod_oneNode_xlens {cap mX S_base localCap B numV maxNodes numComps e cid : ℕ}
    {cnNode leftL rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat : List ℕ}
    {st : RefGraftLocState}
    (hv : RefGraftOneNodeValid cap mX S_base localCap B numV maxNodes numComps e cid cnNode leftL
      rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat st)
    (hbfL : bagFlat.length = cap * B) :
    (refGraftBuildOneNodeModel cap mX S_base localCap B numV e cid cnNode leftL rightL bagLen
        bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat st).2.2.2.2.2.1.length = maxNodes ∧
      (refGraftBuildOneNodeModel cap mX S_base localCap B numV e cid cnNode leftL rightL bagLen
        bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat st).2.2.2.2.2.2.length =
        maxNodes * B := by
  have hs := refGraftBuildOneNodeModel_step_props
    ⟨⟨cap, mX, S_base, localCap, B, numV, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      maxNodes, numComps, e, cid, cnNode, leftL, rightL, bagLen, bagFlat, inX, inF, inBlk, mapV,
      compId, ifaceLen, ifaceFlat, st⟩ hv hbfL _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := hs
  have hxl : st.2.2.2.2.2.1.length = maxNodes := by
    dsimp only [RefGraftOneNodeValid] at hv
    exact hv.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [refGraftBuildOneNodeModel]
  exact ⟨by rw [List.length_set, hxl], h17⟩

/-- The trees of the units keep the lengths of `xBagLen` and `xBag`, under the facts that the
builder of each unit asks for (`RefGraftOneCompValid`). -/
lemma refGraftMod_trees_xlens {cap mX S_base localCap B numV maxNodes numComps : ℕ}
    {cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
     isUnb blkOfCid blk compHead compCount : List ℕ}
    {os0 : RefGraftOuterState}
    (hbfL : bagFlat.length = cap * B)
    (hx0 : os0.2.1.2.2.2.2.2.1.length = maxNodes)
    (hb0 : os0.2.1.2.2.2.2.2.2.length = maxNodes * B)
    (hvalid : ∀ cid < numComps,
      RefGraftOneCompValid cap mX S_base localCap B numV maxNodes numComps cid
        cnNode cnNext leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
        isUnb blkOfCid blk compHead compCount
        (refGraftBuildCompTreesModel cap mX S_base localCap B numV
          cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen
          ifaceFlat isUnb blkOfCid blk compHead compCount cid os0)) :
    ∀ k ≤ numComps,
      (refGraftBuildCompTreesModel cap mX S_base localCap B numV
          cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen
          ifaceFlat isUnb blkOfCid blk compHead compCount k os0).2.1.2.2.2.2.2.1.length =
        maxNodes ∧
      (refGraftBuildCompTreesModel cap mX S_base localCap B numV
          cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen
          ifaceFlat isUnb blkOfCid blk compHead compCount k os0).2.1.2.2.2.2.2.2.length =
        maxNodes * B := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hx0, hb0⟩
  | succ k ih =>
    intro hk
    obtain ⟨hx_k, hb_k⟩ := ih (by wr_omega)
    have hvk := hvalid k (by wr_omega)
    rw [RefGraftOneCompValid_def] at hvk
    dsimp only [refGraftBuildCompTreesModel, refGraftBuildOneCompModel]
    split_ifs with hu
    · wr_set os := refGraftBuildCompTreesModel cap mX S_base localCap B numV
          cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
          isUnb blkOfCid blk compHead compCount k os0
      have hunb : RefGraftUnbCompValid cap mX S_base localCap B numV maxNodes numComps k
          cnNode cnNext leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
          compHead compCount os := hvk.2.2.2.2.1 (by simpa using hu)
      rw [RefGraftUnbCompValid_def] at hunb
      dsimp only [refGraftBuildUnbCompModel]
      -- each node of the tree of unit `k` keeps the two lengths
      have htree : ∀ steps ≤ compCount.getD k 0,
          (refGraftBuildOneTreeModel cap mX S_base localCap B numV (compHead.getD k 0) k
            cnNode cnNext leftL rightL bagLen bagFlat inX
            (refGraftMarkCNModel cnNode cnNext mX (compHead.getD k 0) (compCount.getD k 0) os.1)
            inBlk mapV compId ifaceLen ifaceFlat steps 0 os.2.1).2.2.2.2.2.2.1.length =
            maxNodes ∧
          (refGraftBuildOneTreeModel cap mX S_base localCap B numV (compHead.getD k 0) k
            cnNode cnNext leftL rightL bagLen bagFlat inX
            (refGraftMarkCNModel cnNode cnNext mX (compHead.getD k 0) (compCount.getD k 0) os.1)
            inBlk mapV compId ifaceLen ifaceFlat steps 0 os.2.1).2.2.2.2.2.2.2.length =
            maxNodes * B := by
        intro steps
        induction steps with
        | zero => intro _; exact ⟨hx_k, hb_k⟩
        | succ s _ =>
          intro hs
          have hns := hunb.2.2.2.2.2.2.1 s (by wr_omega)
          dsimp only [refGraftBuildOneTreeModel]
          exact refGraftMod_oneNode_xlens hns hbfL
      exact htree (compCount.getD k 0) le_rfl
    · exact ⟨hx_k, hb_k⟩

/-! ## The weighted trees of Phase 3 -/

/-- One leaf of the weighted trees keeps the lengths of the work arrays of the buckets, when the
array of the counts has room for the `⌈log₂ k⌉ + 1` buckets of the leaf. The proof follows
`refGraftBuildOneLeafModel_lengths`, without the facts about the local arrays. -/
lemma refGraftMod_oneLeaf_blens {ell head k B localCap : ℕ}
    {leafNext unitWeight unitRoot : List ℕ} {st : RefGraftLeafBuildState}
    (hbc : LTree.ceilLog2 k + 1 ≤ st.bCount.length) :
    (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bCount.length = st.bCount.length ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bOff.length = st.bOff.length ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bCur.length = st.bCur.length ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bItems.length = st.bItems.length ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bRoots.length = st.bRoots.length := by
  obtain ⟨bktR, hbkt⟩ : ∃ v, v = refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
      st.bCount st.bOff st.bCur st.bItems := ⟨_, rfl⟩
  obtain ⟨btR, hbt⟩ : ∃ v, v = refGraftBuildBucketTreesModel localCap bktR.2.2.1 bktR.2.2.2.1
      bktR.2.2.2.2.2 (bktR.1 + 1) (0, st.nextFree, st.bRoots, st.locPar, st.locLeft,
        st.locRight) := ⟨_, rfl⟩
  have hBktLen : bktR.2.2.1.length = st.bCount.length ∧ bktR.2.2.2.1.length = st.bOff.length ∧
      bktR.2.2.2.2.1.length = st.bCur.length ∧ bktR.2.2.2.2.2.length = st.bItems.length := by
    rw [hbkt]; dsimp only [refGraftBucketOneLeafModel]
    have hbcZL : (List.replicate (LTree.ceilLog2 k + 1) 0 ++
        st.bCount.drop (LTree.ceilLog2 k + 1)).length = st.bCount.length := by
      simp only [List.length_append, List.length_replicate, List.length_drop]; wr_omega
    have hprefL := refGraftBucketPrefixModel_lengths
      (refGraftBucketCountModel k
        ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
        leafNext unitWeight head
        (List.replicate (LTree.ceilLog2 k + 1) 0 ++ st.bCount.drop (LTree.ceilLog2 k + 1)) k).2
      st.bOff st.bCur (LTree.ceilLog2 k + 1)
    have hscL := refGraftBucketScatterModel_lengths k
      ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
      leafNext unitWeight unitRoot head
      (refGraftBucketPrefixModel
        (refGraftBucketCountModel k
          ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
          leafNext unitWeight head
          (List.replicate (LTree.ceilLog2 k + 1) 0 ++ st.bCount.drop (LTree.ceilLog2 k + 1)) k).2
        (LTree.ceilLog2 k + 1) (0, st.bOff, st.bCur)).2.2 st.bItems k
    dsimp only at hprefL hscL
    exact ⟨by rw [refGraftBucketCountModel_length, hbcZL], hprefL.1, by rw [hscL.1, hprefL.2],
      hscL.2⟩
  have hL1 := refGraftBuildBucketTreesModel_props localCap bktR.2.2.1 bktR.2.2.2.1 bktR.2.2.2.2.2
    st.nextFree st.bRoots st.locPar st.locLeft st.locRight (bktR.1 + 1)
  dsimp only at hL1
  rw [← hbt] at hL1
  have he : (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bCount = bktR.2.2.1 ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bOff = bktR.2.2.2.1 ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bCur = bktR.2.2.2.2.1 ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bItems = bktR.2.2.2.2.2 ∧
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot
        st).bRoots = btR.2.2.1 := by
    subst hbt hbkt
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
  exact ⟨hBktLen.1, hBktLen.2.1, hBktLen.2.2.1, hBktLen.2.2.2, hL1.2.2.2.1⟩

/-- The weighted trees keep the lengths of the work arrays of the buckets, when the array of the
counts has room for the buckets of each leaf. -/
lemma refGraftMod_weighted_blens {B localCap mX : ℕ}
    {leafHead leafCount leafNext unitWeight unitRoot : List ℕ} {st0 : RefGraftLeafBuildState}
    (hbc : ∀ ell < mX, 0 < leafCount.getD ell 0 →
      LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bCount.length) :
    ∀ ell ≤ mX,
      (refGraftBuildWeightedTreesModelU B localCap leafHead leafCount leafNext unitWeight
          unitRoot ell st0).bCount.length = st0.bCount.length ∧
        (refGraftBuildWeightedTreesModelU B localCap leafHead leafCount leafNext unitWeight
          unitRoot ell st0).bOff.length = st0.bOff.length ∧
        (refGraftBuildWeightedTreesModelU B localCap leafHead leafCount leafNext unitWeight
          unitRoot ell st0).bCur.length = st0.bCur.length ∧
        (refGraftBuildWeightedTreesModelU B localCap leafHead leafCount leafNext unitWeight
          unitRoot ell st0).bItems.length = st0.bItems.length ∧
        (refGraftBuildWeightedTreesModelU B localCap leafHead leafCount leafNext unitWeight
          unitRoot ell st0).bRoots.length = st0.bRoots.length := by
  intro ell
  induction ell with
  | zero => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ ell ih =>
    intro hell
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by wr_omega)
    dsimp only [refGraftBuildWeightedTreesModelU]
    split_ifs with hk
    · obtain ⟨g1, g2, g3, g4, g5⟩ := refGraftMod_oneLeaf_blens (ell := ell)
        (head := leafHead.getD ell 0) (B := B) (localCap := localCap) (leafNext := leafNext)
        (unitWeight := unitWeight) (unitRoot := unitRoot)
        (by rw [h1]; exact hbc ell (by wr_omega) hk)
      exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5⟩
    · exact ⟨h1, h2, h3, h4, h5⟩

/-! ## The lengths in a run -/

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-- The array of the last nodes of the chains has one entry per unit. -/
lemma cnLast_len : R.d2.rCN.2.2.2.1.length = R.p1.numComps := by
  unfold RefGraftPhase2In.rCN refGraftCollectCNModel
  rw [refGraftMod_cnLoop_last_len, List.length_replicate]
  rfl

/-- The arrays `xBagLen` and `xBag` of the trees of the units keep their lengths. -/
lemma xlens : R.d2.rT.2.1.2.2.2.2.2.1.length = R.d.maxNodes ∧
    R.d2.rT.2.1.2.2.2.2.2.2.length = R.d.maxNodes * dynBagCap R.d.k := by
  have hbfL : R.d2.bagFlat.length = R.d2.cap * R.d2.B := by
    have h := R.valid2
    rw [RefGraftPhase2Valid_def] at h
    exact h.2.2.2.2.1
  have hx0 : R.d2.os0.2.1.2.2.2.2.2.1.length = R.d2.maxNodes := List.length_replicate
  have hb0 : R.d2.os0.2.1.2.2.2.2.2.2.length = R.d2.maxNodes * R.d2.B := List.length_replicate
  exact refGraftMod_trees_xlens hbfL hx0 hb0
    (fun cid hcid => (R.p2b_spec.2.2.2.2.2.2.2.2 cid hcid).1) R.p1.numComps le_rfl

/-- The work arrays of the buckets of Phase 3 keep the length of a buffer. -/
lemma blens : R.d3.stF.bCount.length = R.d.bufLen ∧ R.d3.stF.bOff.length = R.d.bufLen ∧
    R.d3.stF.bCur.length = R.d.bufLen ∧ R.d3.stF.bItems.length = R.d.bufLen ∧
    R.d3.stF.bRoots.length = R.d.bufLen := by
  have h3 := R.sizes3
  have hbc : ∀ ell < R.d3.mX, 0 < R.d3.grp.2.2.getD ell 0 →
      LTree.ceilLog2 (R.d3.grp.2.2.getD ell 0) + 1 ≤ R.d3.st0.bCount.length := by
    intro ell hell _
    have hc := R.count_le ell hell
    have hl := refGraftMod_ceilLog2_le (R.d3.grp.2.2.getD ell 0)
    change _ ≤ (R.s 41).length
    rw [R.sL 41]
    wr_omega
  obtain ⟨g1, g2, g3, g4, g5⟩ := refGraftMod_weighted_blens hbc R.d3.mX le_rfl
  refine ⟨g1.trans (R.sL 41), g2.trans (R.sL 42), g3.trans (R.sL 43),
    g4.trans List.length_replicate, g5.trans (R.sL 45)⟩

/-- The queue and the depths of the search of `Ds` keep their lengths. -/
lemma bfs_lens : R.d3.bfs.2.1.length = R.d.ms ∧ R.d3.bfs.2.2.1.length = R.d.ms := by
  have h3 := R.sizes3
  obtain ⟨g1, g2, -⟩ := refGraftBfsSModel_lengths R.d3.ms R.d3.B R.d3.localCap R.d3.dxMeta.2.1
    R.d3.locRight1 R.d3.dxMeta.2.2.2 R.d3.locBag1 R.d3.ms
    (1, R.d3.queue0.set 0 R.d3.rootX, R.d3.depS0.set R.d3.rootX 0, R.d3.mapV0)
  have hq : R.d3.queue0.length = R.d.ms := R.take_len 33 _ (by wr_omega)
  have hd : R.d3.depS0.length = R.d.ms := R.take_len 34 _ (by wr_omega)
  refine ⟨?_, ?_⟩
  · change (refGraftBfsSModel _ _ _ _ _ _ _ _ _).2.1.length = _
    rw [g1, List.length_set, hq]
  · change (refGraftBfsSModel _ _ _ _ _ _ _ _ _).2.2.1.length = _
    rw [g2, List.length_set, hd]

/-- The lists of the units of the leaves keep their lengths. -/
lemma grp_lens : R.d3.grp.1.length = expandSubBase R.d.sBL R.d.ms R.d.ms ∧
    R.d3.grp.2.1.length = R.p1.numComps ∧
    R.d3.grp.2.2.length = expandSubBase R.d.sBL R.d.ms R.d.ms := by
  have h3 := R.sizes3
  obtain ⟨g1, g2, g3⟩ := refGraftGroupByLeafModel_lengths R.d3.tl R.d3.numComps R.d3.leafHead0
    R.d3.leafNext0 (List.replicate R.d3.mX 0)
  refine ⟨g1.trans (R.take_len 36 _ (by wr_omega)), g2.trans (R.take_len 37 _ (by wr_omega)),
    g3.trans List.length_replicate⟩

/-- The target leaves have one entry per unit. -/
lemma tl_len : R.d3.tl.length = R.p1.numComps := by
  rw [show R.d3.tl = refGraftFindLeavesLoopModel R.d3.rootX R.d3.B R.d3.localCap R.d3.locRight1
      R.d3.dxMeta.2.2.2 R.d3.locBag1 R.d3.ifaceLen R.d3.ifaceFlat R.d3.bfs.2.2.2 R.d3.bfs.2.2.1
      R.d3.numComps R.d3.targetLeaf0 from rfl, refGraftFindLeavesLoopModel_length]
  exact R.take_len 35 _ (by have := R.sizes3; wr_omega)

end RefGraftRun

end MinorDecomp.Dyn
