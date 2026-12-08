module

public import MinorDecomp.Dyn.WramRefineGraftBridge3j
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Graft — Phase 3b Semantic Bridge (Part 2): Local TD Contract & `RefGraftLocalTDOut`

This file completes the Phase 3b pure semantic bridge:
1. `refGraftBuildCompTreesModel_lr_le`: proves that `refGraftBuildCompTreesModel` preserves
   `locLeft[u] ≤ localCap ∧ locRight[u] ≤ localCap` on all `u < localCap`.
2. `refGraft_phase3b_spec`: consumes `refGraft_phase3b_realize` (`Bridge3j`), verifies the
   full child (`hch_new`), bag (`hbag_new`), and blockage-adhesion (`hadh_blk`) invariants, and
   returns `RefGraftLocalTDOut` (`Bridge3i`) ready for the Phase 4 installation bridges.
-/

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: `locLeft`/`locRight ≤ localCap` Preservation for Phase 2b -/

section RefGraftPhase2bLRBound

private lemma refGraftAttachModel_lr_le {localCap par child : ℕ} {parL leftL rightL : List ℕ}
    (hlL : leftL.length = localCap) (hrL : rightL.length = localCap)
    (hch : child < localCap)
    (hle : ∀ u < localCap, leftL.getD u localCap ≤ localCap ∧ rightL.getD u localCap ≤ localCap) :
    let res := refGraftAttachModel localCap par child parL leftL rightL
    res.2.1.length = localCap ∧ res.2.2.length = localCap ∧
    ∀ u < localCap, res.2.1.getD u localCap ≤ localCap ∧ res.2.2.getD u localCap ≤ localCap := by
  dsimp only [refGraftAttachModel]
  split_ifs with h
  · refine ⟨by rw [List.length_set, hlL], hrL, fun u hu => ⟨?_, (hle u hu).2⟩⟩
    by_cases hup : u = par
    · subst hup
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlL]; exact hu), List.getElem_set_self]
      exact le_of_lt hch
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlL]; exact hu),
        List.getElem_set_ne (Ne.symm hup), ← List.getD_eq_getElem _ _ (by rw [hlL]; exact hu)]
      exact (hle u hu).1
  · refine ⟨hlL, by rw [List.length_set, hrL], fun u hu => ⟨(hle u hu).1, ?_⟩⟩
    by_cases hup : u = par
    · subst hup
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hrL]; exact hu), List.getElem_set_self]
      exact le_of_lt hch
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hrL]; exact hu),
        List.getElem_set_ne (Ne.symm hup), ← List.getD_eq_getElem _ _ (by rw [hrL]; exact hu)]
      exact (hle u hu).2

private lemma refGraftProcessChildModel_lr_le {cap mX S_base localCap B numV ch cid u e xLen : ℕ}
    {inF inBlk compId locPar locLeft locRight xBagLen xBag : List ℕ}
    (hlL : locLeft.length = localCap) (hrL : locRight.length = localCap)
    (h1 : ch < cap → 1 < inF.getD ch 0 → inF.getD ch 0 - 2 < localCap)
    (h2 : ch < cap → ¬ (1 < inF.getD ch 0) → 0 < inBlk.getD ch 0 → S_base + (inBlk.getD ch 0 - 1) < localCap)
    (hle : ∀ v < localCap, locLeft.getD v localCap ≤ localCap ∧ locRight.getD v localCap ≤ localCap) :
    let r := refGraftProcessChildModel cap mX S_base localCap B numV ch cid u e xLen
      inF inBlk compId locPar locLeft locRight xBagLen xBag
    r.2.2.1.length = localCap ∧ r.2.2.2.1.length = localCap ∧
    ∀ v < localCap, r.2.2.1.getD v localCap ≤ localCap ∧ r.2.2.2.1.getD v localCap ≤ localCap := by
  unfold refGraftProcessChildModel
  by_cases hlt : ch < cap
  · simp only [hlt, ↓reduceIte]
    by_cases hf : 1 < inF.getD ch 0
    · simp only [hf, ↓reduceIte]
      exact refGraftAttachModel_lr_le hlL hrL (h1 hlt hf) hle
    · simp only [hf, ↓reduceIte]
      by_cases hb : 0 < inBlk.getD ch 0
      · simp only [hb, ↓reduceIte]
        by_cases hc : compId.getD (numV + (inBlk.getD ch 0 - 1)) 0 = cid
        · simp only [hc, ↓reduceIte]
          exact refGraftAttachModel_lr_le hlL hrL (h2 hlt hf hb) hle
        · simp only [hc, ↓reduceIte]; exact ⟨hlL, hrL, hle⟩
      · simp only [hb, ↓reduceIte]; exact ⟨hlL, hrL, hle⟩
  · simp only [hlt, ↓reduceIte]; exact ⟨hlL, hrL, hle⟩

/-- `refGraftBuildCompTreesModel` preserves `locLeft[u] ≤ localCap ∧ locRight[u] ≤ localCap`
for all `u < localCap`, given the per-component validity bundle returned by
`refGraft_buildCompTrees_spec`. -/
public lemma refGraftBuildCompTreesModel_lr_le {cap mX S_base localCap B numV maxNodes numComps : ℕ}
    {cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
     isUnb blkOfCid blk compHead compCount : List ℕ}
    {os0 : RefGraftOuterState}
    (hl0 : os0.2.1.2.1.length = localCap) (hr0 : os0.2.1.2.2.1.length = localCap)
    (hle0 : ∀ u < localCap, os0.2.1.2.1.getD u localCap ≤ localCap ∧ os0.2.1.2.2.1.getD u localCap ≤ localCap)
    (hvalid : ∀ cid < numComps,
      let os := refGraftBuildCompTreesModel cap mX S_base localCap B numV
        cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
        isUnb blkOfCid blk compHead compCount cid os0
      RefGraftOneCompValid cap mX S_base localCap B numV maxNodes numComps cid
        cnNode cnNext leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
        isUnb blkOfCid blk compHead compCount os) :
    ∀ k ≤ numComps,
      let os := refGraftBuildCompTreesModel cap mX S_base localCap B numV
        cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
        isUnb blkOfCid blk compHead compCount k os0
      os.2.1.2.1.length = localCap ∧ os.2.1.2.2.1.length = localCap ∧
      ∀ u < localCap, os.2.1.2.1.getD u localCap ≤ localCap ∧ os.2.1.2.2.1.getD u localCap ≤ localCap := by
  intro k; induction k with
  | zero => intro _; exact ⟨hl0, hr0, hle0⟩
  | succ k ih =>
    intro hk
    obtain ⟨hl_k, hr_k, hle_k⟩ := ih (by wr_omega)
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
      have htree : ∀ steps ≤ compCount.getD k 0,
          let inF1 := refGraftMarkCNModel cnNode cnNext mX (compHead.getD k 0) (compCount.getD k 0) os.1
          let res := refGraftBuildOneTreeModel cap mX S_base localCap B numV (compHead.getD k 0) k
            cnNode cnNext leftL rightL bagLen bagFlat inX inF1 inBlk mapV compId ifaceLen ifaceFlat steps 0 os.2.1
          res.2.2.1.length = localCap ∧ res.2.2.2.1.length = localCap ∧
          ∀ u < localCap, res.2.2.1.getD u localCap ≤ localCap ∧ res.2.2.2.1.getD u localCap ≤ localCap := by
        intro steps; induction steps with
        | zero => intro _; exact ⟨hl_k, hr_k, hle_k⟩
        | succ s ihs =>
          intro hs
          obtain ⟨hls, hrs, hles⟩ := ihs (by wr_omega)
          have hns := hunb.2.2.2.2.2.2.1 s (by wr_omega)
          dsimp only [refGraftBuildOneTreeModel, refGraftBuildOneNodeModel]
          have hch_all := hns.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hchL := hch_all (leftL.getD (cnNode.getD (refGraftChainAt cnNext (compHead.getD k 0) s) 0) cap) (by simp)
          have hchR := hch_all (rightL.getD (cnNode.getD (refGraftChainAt cnNext (compHead.getD k 0) s) 0) cap) (by simp)
          refine refGraftProcessChildModel_lr_le ?_ ?_
            (fun h1 h2 => (hchR.1 h1 h2).2.1) (fun h1 h2 h3 => (hchR.2 h1 h2 h3).2) ?_
          · exact (refGraftProcessChildModel_lr_le hls hrs
              (fun h1 h2 => (hchL.1 h1 h2).2.1) (fun h1 h2 h3 => (hchL.2 h1 h2 h3).2) hles).1
          · exact (refGraftProcessChildModel_lr_le hls hrs
              (fun h1 h2 => (hchL.1 h1 h2).2.1) (fun h1 h2 h3 => (hchL.2 h1 h2 h3).2) hles).2.1
          · exact (refGraftProcessChildModel_lr_le hls hrs
              (fun h1 h2 => (hchL.1 h1 h2).2.1) (fun h1 h2 h3 => (hchL.2 h1 h2 h3).2) hles).2.2
      exact htree (compCount.getD k 0) le_rfl
    · exact ⟨hl_k, hr_k, hle_k⟩

end RefGraftPhase2bLRBound

/-! ## Section 2: Full Phase 3b Contract (`refGraft_phase3b_spec`) -/

section RefGraftPhase3bSpec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full Phase 3b semantic bridge: produces `RefGraftLocalTDOut` (`Bridge3i`) with exact
`kNew = mX + cn.nCN + p1.numComps`, `rootLoc = DX.tree.root`, and exact local arrays
`st.locPar .. st.locBag`. -/
public lemma refGraft_phase3b_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap nTot nBlk maxNodes ms capIn capX S_base localCap : ℕ}
    {nid : V → ℕ} {blkL : List ℕ}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hnid_inj : Function.Injective nid)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_nd : (blkL.take nBlk).Nodup)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (p2b : RefGraftPhase2bOut G VG AT Tpref X n B cap nTot nBlk maxNodes
      (expandSubBase inBL ms ms) S_base localCap nid blkL p1 cn)
    (hp2b_lr_le : ∀ e < cn.nCN,
      p2b.locLeft.getD (expandSubBase inBL ms ms + e) localCap ≤ localCap ∧
      p2b.locRight.getD (expandSubBase inBL ms ms + e) localCap ≤ localCap)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (hS_base : expandSubBase inBL ms ms + cn.nCN + p1.numComps ≤ S_base)
    (hlocalCap : localCap = S_base + nBlk)
    {st0 : RefGraftLeafBuildState}
    (hst0_nf : st0.nextFree = expandSubBase inBL ms ms + cn.nCN)
    (hst0_bc : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bCount.length)
    (hst0_bo : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bOff.length)
    (hst0_bu : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bCur.length)
    (hst0_bi : p1.numComps ≤ st0.bItems.length)
    (hst0_br : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bRoots.length)
    (hst0_pL : st0.locPar.length = localCap) (hst0_lL : st0.locLeft.length = localCap)
    (hst0_rL : st0.locRight.length = localCap) (hst0_blL : st0.locBL.length = localCap)
    (hst0_bfL : st0.locBag.length = localCap * B)
    (hst0_dx : ∀ u : Fin (expandSubBase inBL ms ms),
      let DX := expandedTD hIn hExp hmX_le
      (match DX.tree.parent u with
        | none => st0.locPar.getD u.1 localCap = localCap
        | some p => st0.locPar.getD u.1 localCap = p.1) ∧
      (st0.locLeft.getD u.1 localCap < localCap →
        ∃ c : Fin (expandSubBase inBL ms ms), c.1 = st0.locLeft.getD u.1 localCap ∧ DX.tree.parent c = some u) ∧
      (st0.locRight.getD u.1 localCap < localCap →
        ∃ c : Fin (expandSubBase inBL ms ms), c.1 = st0.locRight.getD u.1 localCap ∧ DX.tree.parent c = some u) ∧
      (st0.locLeft.getD u.1 localCap < localCap → st0.locRight.getD u.1 localCap < localCap →
        st0.locLeft.getD u.1 localCap ≠ st0.locRight.getD u.1 localCap) ∧
      (∀ c : Fin (expandSubBase inBL ms ms), DX.tree.parent c = some u →
        c.1 = st0.locLeft.getD u.1 localCap ∨ c.1 = st0.locRight.getD u.1 localCap) ∧
      st0.locLeft.getD u.1 localCap ≤ localCap ∧ st0.locRight.getD u.1 localCap ≤ localCap ∧
      st0.locBL.getD u.1 0 = (DX.bag u).card ∧ (DX.bag u).card ≤ B ∧
      flatRow st0.locBag B u.1 = encodeBagRow B (DX.bag u))
    (hst0_hi : ∀ u < localCap, expandSubBase inBL ms ms ≤ u →
      st0.locPar.getD u localCap = p2b.locPar.getD u localCap ∧
      st0.locLeft.getD u localCap = p2b.locLeft.getD u localCap ∧
      st0.locRight.getD u localCap = p2b.locRight.getD u localCap ∧
      st0.locBL.getD u 0 = p2b.locBL.getD u 0 ∧
      flatRow st0.locBag B u = flatRow p2b.locBag B u) :
    let mX := expandSubBase inBL ms ms
    let DX := expandedTD hIn hExp hmX_le
    let st := refGraftBuildWeightedTreesModelU B localCap
      p3a.leafHead p3a.leafCount p3a.leafNext p2b.unitWeight p2b.unitRoot mX st0
    ∃ out : RefGraftLocalTDOut G VG AT hAT hbin Tpref hpref hne X hmin
        n B BX cap nTot nBlk S_base localCap nid blkL D_s
        inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
        hIn hExp hmX_le hbinX p1 p3a,
      out.kNew = mX + cn.nCN + p1.numComps ∧
      out.rootLoc.1 = DX.tree.root.1 ∧
      out.locPar = st.locPar ∧ out.locLeft = st.locLeft ∧
      out.locRight = st.locRight ∧ out.locBL = st.locBL ∧ out.locBag = st.locBag := by
  let D := AT.toRootedTD
  let mX := expandSubBase inBL ms ms
  let DX := expandedTD hIn hExp hmX_le
  let kNew := mX + cn.nCN + p1.numComps
  have hcore_ne := refGraft_phase3b_realize hAT hbin hpref hne hmin hnid_inj hblkL_len hblkL_nd hblkL_mem
    hIn hExp hmX_le hbinX p1 cn p2b p3a hS_base hlocalCap hst0_nf hst0_bc hst0_bo hst0_bu hst0_bi hst0_br
    hst0_pL hst0_lL hst0_rL hst0_blL hst0_bfL hst0_dx hst0_hi
  dsimp only at hcore_ne ⊢
  revert hcore_ne
  generalize refGraftBuildWeightedTreesModelU B localCap
    p3a.leafHead p3a.leafCount p3a.leafNext p2b.unitWeight p2b.unitRoot mX st0 = st
  rintro ⟨core⟩
  have htgt_lt : ∀ cid < p1.numComps, p3a.targetLeaf.getD cid 0 < mX := fun cid hcid => by
    rw [p3a.htgt_eq cid hcid]; exact (p3a.leafOf _).2
  have hsum_mX : refGraftLeafCountSum p3a.leafCount mX = p1.numComps :=
    refGraftLeafCountSum_eq_numComps htgt_lt p3a.hgroup_cnt
  have hnTot_le : nTot ≤ p1.expOrd.length := by
    by_contra hlt; push Not at hlt
    have hcard : (p1.expOrd.take nTot).length = nTot := by
      have htoF : (p1.expOrd.take nTot).toFinset = (exploration G VG D Tpref X).image nid := by
        ext s; rw [List.mem_toFinset, Finset.mem_image, p1.hexp_mem]
      rw [← List.toFinset_card_of_nodup p1.hexp_nd, htoF, Finset.card_image_of_injective _ hnid_inj, p1.hnTot]
    rw [List.length_take] at hcard; wr_omega
  have hblk_idx_ex : ∀ b ∈ blockages G VG D Tpref X, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b := fun b hb => by
    have hmem : nid b ∈ blkL.take nBlk := (hblkL_mem (nid b)).mpr ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hmem; obtain ⟨i, hi, heq⟩ := hmem
    rw [List.length_take] at hi
    refine ⟨i, by wr_omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; rwa [List.getElem_take] at heq
  have hblk_idx_uniq : ∀ i1 < nBlk, ∀ i2 < nBlk, blkL.getD i1 0 = blkL.getD i2 0 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    have hg1 : (blkL.take nBlk)[i1]'(by rw [List.length_take]; wr_omega) = blkL.getD i1 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    have hg2 : (blkL.take nBlk)[i2]'(by rw [List.length_take]; wr_omega) = blkL.getD i2 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    exact (List.Nodup.getElem_inj_iff hblkL_nd).mp (hg1.trans (heq.trans hg2.symm))
  have hblk_of_idx : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG D Tpref X, blkL.getD bIdx 0 = nid b := by
    intro bIdx hbIdx
    have hmem : blkL.getD bIdx 0 ∈ blkL.take nBlk := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have : blkL[bIdx]'(by wr_omega) = (blkL.take nBlk)[bIdx]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨b, hb, hbn⟩ := (hblkL_mem _).mp hmem
    exact ⟨b, hb, hbn.symm⟩
  have hnode_inj_c : ∀ cid' < p1.numComps, ∀ k1 < cn.compCount.getD cid' 0, ∀ k2 < cn.compCount.getD cid' 0,
      cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k1) 0 =
        cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k2) 0 → k1 = k2 := by
    intro cid' hcid' k1 h1 k2 h2 heq; by_contra hne12
    have he1 := cn.hchain_expIdx_lt _ (cn.hchain_lt cid' hcid' k1 h1)
    have he2 := cn.hchain_expIdx_lt _ (cn.hchain_lt cid' hcid' k2 h2)
    have hg1 : (p1.expOrd.take nTot)[cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k1)]'(by rw [List.length_take]; wr_omega) =
        cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k1) 0 := by
      rw [List.getElem_take, ← List.getD_eq_getElem _ _ (by wr_omega), he1.2]
    have hg2 : (p1.expOrd.take nTot)[cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k2)]'(by rw [List.length_take]; wr_omega) =
        cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k2) 0 := by
      rw [List.getElem_take, ← List.getD_eq_getElem _ _ (by wr_omega), he2.2]
    have hexp_eq := (List.Nodup.getElem_inj_iff p1.hexp_nd).mp (hg1.trans (heq.trans hg2.symm))
    rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
    · have := cn.hchain_strictDec cid' hcid' k1 k2 hlt h2; wr_omega
    · have := cn.hchain_strictDec cid' hcid' k2 k1 hgt h1; wr_omega
  have hcn_info : ∀ e < cn.nCN,
      ∃ (cid : ℕ) (hcid : cid < p1.numComps) (C : Finset ℕ) (k' : ℕ) (hk' : k' < cn.compCount.getD cid 0) (t : V),
        cid = cn.ownerCid e ∧
        (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C ∧
        C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C ∧
        refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k' = e ∧
        cn.cnNode.getD e 0 = nid t := by
    intro e he
    obtain ⟨hcid_lt, k', hk', hke⟩ := cn.howner_in_chain e he
    have hcid_unb : p1.isUnb.getD (cn.ownerCid e) 0 = 1 := by
      rcases p1.hisUnb_bool _ hcid_lt with hu | hb
      · exact hu
      · obtain ⟨b, hb_eq, _, _, _⟩ := (p1.hisUnb_zero_iff _ hcid_lt).mp hb
        have := cn.hblk_zero _ hcid_lt b hb_eq; wr_omega
    obtain ⟨C, hC⟩ := (p1.hisUnb_iff _ hcid_lt).mp hcid_unb
    have hCm : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
      have hm := (p1.eUnit ⟨cn.ownerCid e, hcid_lt⟩).2; rw [hC] at hm
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨C', hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'
      · cases hE
    have hexp := cn.hchain_expIdx_lt e he
    have hmem_exp : cn.cnNode.getD e 0 ∈ p1.expOrd.take nTot := by
      rw [hexp.2, List.getD_eq_getElem _ _ (by wr_omega)]
      have : p1.expOrd[cn.expIdxOf e]'(by wr_omega) = (p1.expOrd.take nTot)[cn.expIdxOf e]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨t, _, htn⟩ := (p1.hexp_mem _).mp hmem_exp
    exact ⟨cn.ownerCid e, hcid_lt, C, k', hk', t, rfl, hC, hCm.1, hCm.2, hke, htn.symm⟩
  have hroots_disj : ∀ cid < p1.numComps,
      p2b.unitRoot.getD cid 0 < mX + cn.nCN ∨ S_base ≤ p2b.unitRoot.getD cid 0 := by
    intro cid hcid
    rcases p1.hisUnb_bool cid hcid with hu | hb
    · obtain ⟨C, hC⟩ := (p1.hisUnb_iff cid hcid).mp hu
      have he := cn.hchain_lt cid hcid (cn.compCount.getD cid 0 - 1) (by have := cn.hunb_pos cid hcid C hC; wr_omega)
      rw [(p2b.hroot_unb cid hcid C hC).1]; exact Or.inl (by wr_omega)
    · obtain ⟨b, hb_eq, hbIdx, hbEq, _⟩ := (p1.hisUnb_zero_iff cid hcid).mp hb
      rw [(p2b.hroot_blk cid hcid b hb_eq _ hbIdx hbEq).1]; exact Or.inr (by wr_omega)
  have hpar_dx_eq : ∀ u < mX, st.locPar.getD u localCap = st0.locPar.getD u localCap := fun u hu =>
    core.hwt_par_u u (by wr_omega) (fun cid hcid _ => by
      rcases p1.hisUnb_bool cid hcid with hu' | hb'
      · obtain ⟨C, hC⟩ := (p1.hisUnb_iff cid hcid).mp hu'
        rw [(p2b.hroot_unb cid hcid C hC).1]; wr_omega
      · obtain ⟨b, hb_eq, hbIdx, hbEq, _⟩ := (p1.hisUnb_zero_iff cid hcid).mp hb'
        rw [(p2b.hroot_blk cid hcid b hb_eq _ hbIdx hbEq).1]; wr_omega) (by wr_omega)
  have hpar_cn_eq : ∀ e < cn.nCN, (∀ cid < p1.numComps, mX + e ≠ p2b.unitRoot.getD cid 0) →
      st.locPar.getD (mX + e) localCap = p2b.locPar.getD (mX + e) localCap := fun e he hnr =>
    (core.hwt_par_u (mX + e) (by wr_omega) (fun cid hcid _ => hnr cid hcid) (by wr_omega)).trans
      (hst0_hi (mX + e) (by wr_omega) (by wr_omega)).1
  have hpar_blk_eq : ∀ bIdx < nBlk, (∀ cid < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD cid 0) →
      st.locPar.getD (S_base + bIdx) localCap = p2b.locPar.getD (S_base + bIdx) localCap := fun bIdx hbIdx hnr =>
    (core.hwt_par_u (S_base + bIdx) (by wr_omega) (fun cid hcid _ => hnr cid hcid) (by wr_omega)).trans
      (hst0_hi (S_base + bIdx) (by wr_omega) (by wr_omega)).1
  -- Reusable helper: any `unitRoot[cid]` has `st.locPar` inside leaf `targetLeaf[cid]`'s `Ico` (hence `≥ mX + cn.nCN`)
  have hpar_unitRoot_mem : ∀ cid (hcid : cid < p1.numComps),
      let j := p3a.targetLeaf.getD cid 0
      let baseJ := mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j
      let kJ := p3a.leafCount.getD j 0
      baseJ ≤ st.locPar.getD (p2b.unitRoot.getD cid 0) localCap ∧
      st.locPar.getD (p2b.unitRoot.getD cid 0) localCap < baseJ + kJ := by
    intro cid hcid
    wr_set j := p3a.targetLeaf.getD cid 0
    have hj_lt : j < mX := htgt_lt cid hcid
    have hj_pos : 0 < p3a.leafCount.getD j 0 := by
      rw [p3a.hgroup_cnt j hj_lt]
      exact List.length_pos_iff_exists_mem.mpr ⟨cid, (refGraftLeafComps_mem_iff ..).mpr ⟨hcid, rfl⟩⟩
    obtain ⟨_, _, hflatJ, _, _, _, _, _, _⟩ := core.hwt_done j hj_lt hj_pos
    have hmemL : p2b.unitRoot.getD cid 0 ∈ ((refGraftWeightedLTree (fun c => p2b.unitWeight.getD c 0)
        (refGraftLeafComps p3a.targetLeaf p1.numComps j)
        (List.ne_nil_of_length_pos (by rw [← p3a.hgroup_cnt j hj_lt]; exact hj_pos))).map (fun c => p2b.unitRoot.getD c 0)).leaves := by
      rw [LTree.leaves_map, List.mem_map]
      refine ⟨cid, ?_, rfl⟩
      have hpos_c : ∀ c ∈ refGraftLeafComps p3a.targetLeaf p1.numComps j, 1 ≤ p2b.unitWeight.getD c 0 := by
        intro c hc
        have hclt := (refGraftLeafComps_mem_iff .. |>.mp hc).1
        rw [p2b.hweight_eq c hclt]
        cases (p1.eUnit ⟨c, hclt⟩).1 with
        | unblocked C' => exact D.tree.one_le_height (homeBag G VG D Tpref X C')
        | blocked b' => exact D.tree.one_le_height b'
      exact (refGraftWeightedLTree_spec _ _
        (List.ne_nil_of_length_pos (by rw [← p3a.hgroup_cnt j hj_lt]; exact hj_pos)) hpos_c).1.mem_iff.mpr
        ((refGraftLeafComps_mem_iff ..).mpr ⟨hcid, rfl⟩)
    rcases (hflatJ.internal_children).2.2.2 _ hmemL with hp1 | hp2
    · rw [hp1, hst0_nf]; exact ⟨by wr_omega, by wr_omega⟩
    · have hI := Finset.mem_Ico.mp hp2; rw [hst0_nf] at hI; exact ⟨hI.1, by wr_omega⟩
  -- Reusable helper: an associated blockage `b ∈ assocBlockages C` is NEVER any `unitRoot`
  have hblk_assoc_not_root : ∀ (cid : ℕ) (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
      ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b → b ∈ assocBlockages G VG D Tpref X C →
      ∀ c' < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD c' 0 := by
    intro cid hcid C hC bIdx hbIdx b hbEq hbA c' hc' heq
    rcases p1.hisUnb_bool c' hc' with hu' | hb'
    · obtain ⟨C', hC'⟩ := (p1.hisUnb_iff c' hc').mp hu'
      have he' := cn.hchain_lt c' hc' (cn.compCount.getD c' 0 - 1) (by have := cn.hunb_pos c' hc' C' hC'; wr_omega)
      rw [(p2b.hroot_unb c' hc' C' hC').1] at heq; wr_omega
    · obtain ⟨b', hb'_eq, hbIdx', hbEq', _⟩ := (p1.hisUnb_zero_iff c' hc').mp hb'
      rw [(p2b.hroot_blk c' hc' b' hb'_eq _ hbIdx' hbEq').1] at heq
      have hi_eq : bIdx = p1.blkOfCid.getD c' 0 := by wr_omega
      have hbb' : b = b' := hnid_inj (hbEq.symm.trans (hi_eq ▸ hbEq'))
      subst hbb'
      have hm' := (p1.eUnit ⟨c', hc'⟩).2; rw [hb'_eq] at hm'
      have hadhX : D.adhesion b ⊆ X := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm'
        rcases hm' with ⟨_, _, hE⟩ | ⟨_, hb'', hE⟩; · cases hE
        · cases hE; exact hb''.2
      have hCm : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
        have hm := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hm
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
        rcases hm with ⟨C', hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'
        · cases hE
      have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hCm.1
      have ha' : b ∈ blockages G VG D Tpref X ∧ (C ∩ AT.bag b).Nonempty := by
        simpa [assocBlockages, hCm.2] using hbA
      obtain ⟨v, hv⟩ := ha'.2; obtain ⟨hvC, hvb⟩ := Finset.mem_inter.mp hv
      have hvNX : v ∉ X := (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hAT.1 hpref hne hmin hvC)).2
      have hvComp : v ∈ D.component b := (D.mem_component_iff).mpr
        ⟨⟨b, AT.tree.ancestor_refl b, hvb⟩, fun ha => hvNX (hadhX ha)⟩
      have hdisj := refGraftUnits_disjoint_verts hAT.1 hpref hne hmin
        (p1.eUnit ⟨cid, hcid⟩).2 (p1.eUnit ⟨c', hc'⟩).2 (by rw [hC, hb'_eq]; intro h; cases h)
      rw [hC, hb'_eq] at hdisj
      exact Finset.disjoint_left.mp hdisj hvC hvComp
  -- Helper: `homeBag C` is an ancestor of every `t ∈ exploration` meeting `C`
  have hhome_anc : ∀ {C : Finset ℕ}, IsCollectedComp G VG D Tpref X C → IsUnblocked G VG D Tpref X C →
      ∀ {t : V}, t ∈ exploration G VG D Tpref X → (C ∩ AT.bag t).Nonempty →
      AT.tree.Ancestor (homeBag G VG D Tpref X C) t := by
    intro C hcol hunb t htE ⟨v, hv⟩
    obtain ⟨hvC, hvt⟩ := Finset.mem_inter.mp hv
    rcases homeBag_spec hAT.1 hpref hne hmin hcol with ⟨_, _, hall⟩ | ⟨hblk, _, _⟩
    · exact hall t ⟨v, hvC, Finset.mem_biUnion.mpr ⟨t, htE, hvt⟩, hvt⟩
    · obtain ⟨w, hwC, hwE⟩ := hunb; exact absurd hwE (hblk w hwC)
  -- Parent bounds from `core.D_loc`
  have hpar_lt_kNew : ∀ u : Fin kNew, u ≠ ⟨DX.tree.root.1, by wr_omega⟩ → st.locPar.getD u.1 localCap < kNew := by
    intro u hne_r
    have hmem_ne : Sum.inl u ≠ core.D_loc.tree.root := by
      rw [core.hD_root]; intro h; exact hne_r (Sum.inl.inj h)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (fun h => hmem_ne (core.D_loc.tree.parent_eq_none_iff.mp h))
    rw [core.hD_par_inl] at hq
    by_contra hge; rw [dite_eq_right hge] at hq; cases hq
  have hpar_blk_lt_kNew : ∀ (b : V) (hb : b ∈ blockages G VG D Tpref X) (bIdx : ℕ) (hbIdx : bIdx < nBlk),
      blkL.getD bIdx 0 = nid b → st.locPar.getD (S_base + bIdx) localCap < kNew := by
    intro b hb bIdx hbIdx hbEq
    have hmem_ne : (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩ : RefGraftLocV G VG D Tpref X kNew) ≠ core.D_loc.tree.root := by
      rw [core.hD_root]; intro h; cases h
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (fun h => hmem_ne (core.D_loc.tree.parent_eq_none_iff.mp h))
    rw [core.hD_par_blk b hb bIdx hbIdx hbEq] at hq
    by_contra hge; rw [dite_eq_right hge] at hq; cases hq
  -- Package `RefGraftLocalTDOut`
  refine ⟨{
    kNew := kNew
    rootLoc := ⟨DX.tree.root.1, by wr_omega⟩
    locPar := st.locPar
    locLeft := st.locLeft
    locRight := st.locRight
    locBL := st.locBL
    locBag := st.locBag
    D_loc := core.D_loc
    hkNew_le := hS_base
    hpar_len := core.hst_pL
    hleft_len := core.hst_lL
    hright_len := core.hst_rL
    hbl_len := core.hst_blL
    hbag_len := core.hst_bfL
    hroot_eq := core.hD_root
    hiso := core.hiso
    hpar_new_none := (hpar_dx_eq DX.tree.root.1 DX.tree.root.2).trans (by
      have hrp := (hst0_dx DX.tree.root).1; rwa [DX.tree.parent_root] at hrp)
    hpar_new_some := fun u hne_r =>
      ⟨⟨st.locPar.getD u.1 localCap, hpar_lt_kNew u hne_r⟩, rfl,
        by rw [core.hD_par_inl, dite_eq_left (hpar_lt_kNew u hne_r)]⟩
    hpar_blk := fun bIdx hbIdx b hbEq hb =>
      ⟨⟨st.locPar.getD (S_base + bIdx) localCap, hpar_blk_lt_kNew b hb bIdx hbIdx hbEq⟩, rfl,
        by rw [core.hD_par_blk b hb bIdx hbIdx hbEq, dite_eq_left (hpar_blk_lt_kNew b hb bIdx hbIdx hbEq)]⟩
    hpar_kept_nonblk := core.hD_par_nonblk
    hch_new := ?_
    hbag_new := ?_
    hbag_kept := core.hD_bag_inr
    hadh_blk := ?_
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- `hch_new`
    intro u
    have hchild_of_par : ∀ cU < localCap, st.locPar.getD cU localCap = u.1 →
        (∃ v : Fin kNew, cU = v.1 ∧ core.D_loc.tree.parent (Sum.inl v) = some (Sum.inl u)) ∨
        (∃ bIdx < nBlk, ∃ b : V, ∃ hb : b ∈ blockages G VG D Tpref X,
          cU = S_base + bIdx ∧ blkL.getD bIdx 0 = nid b ∧
          core.D_loc.tree.parent (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = some (Sum.inl u)) := by
      intro cU hcU hpU
      by_cases hck : cU < kNew
      · left; refine ⟨⟨cU, hck⟩, rfl, ?_⟩
        rw [core.hD_par_inl, dite_eq_left (by rw [hpU]; exact u.2)]; congr 2; exact Fin.ext hpU
      · by_cases hcs : cU < S_base
        · exfalso
          have h1 := core.hwt_par_u cU hcU (fun cid hcid _ => by
            rcases hroots_disj cid hcid with h1 | h2 <;> wr_omega) (by wr_omega)
          have h2 := (hst0_hi cU hcU (by wr_omega)).1
          have h3 := (p2b.hint_untouched cU (by wr_omega) hcs).1
          rw [h1, h2, h3] at hpU; have := u.2; wr_omega
        · right
          wr_set bIdx := cU - S_base
          have hbIdx : bIdx < nBlk := by wr_omega
          obtain ⟨b, hbB, hbEq⟩ := hblk_of_idx bIdx hbIdx
          refine ⟨bIdx, hbIdx, b, hbB, by wr_omega, hbEq, ?_⟩
          have hpU' : st.locPar.getD (S_base + bIdx) localCap = u.1 := by convert hpU using 2; wr_omega
          rw [core.hD_par_blk b hbB bIdx hbIdx hbEq, dite_eq_left (by rw [hpU']; exact u.2)]
          congr 2; exact Fin.ext hpU'
    have hpar_of_child_inl : ∀ v : Fin kNew, core.D_loc.tree.parent (Sum.inl v) = some (Sum.inl u) →
        st.locPar.getD v.1 localCap = u.1 := by
      intro v hv; rw [core.hD_par_inl] at hv
      split_ifs at hv with hlt
      exact congrArg Fin.val (Sum.inl.inj (Option.some.inj hv))
    have hpar_of_child_inr : ∀ x : { x : V // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x },
        core.D_loc.tree.parent (Sum.inr x) = some (Sum.inl u) →
        ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid x.1 ∧ st.locPar.getD (S_base + bIdx) localCap = u.1 := by
      intro x hx
      by_cases hxb : x.1 ∈ blockages G VG D Tpref X
      · obtain ⟨bIdx, hbIdx, hbEq⟩ := hblk_idx_ex x.1 hxb
        have hx_eq : x = ⟨x.1, x.1, hxb, AT.tree.ancestor_refl x.1⟩ := rfl
        rw [hx_eq, core.hD_par_blk x.1 hxb bIdx hbIdx hbEq] at hx
        split_ifs at hx with hlt
        exact ⟨bIdx, hbIdx, hbEq, congrArg Fin.val (Sum.inl.inj (Option.some.inj hx))⟩
      · obtain ⟨_, _, hpx⟩ := core.hD_par_nonblk x hxb
        rw [hpx] at hx; cases hx
    have hconv_of_two : ∀ (l r : ℕ), l < localCap → r < localCap → l ≠ r →
        st.locPar.getD l localCap = u.1 → st.locPar.getD r localCap = u.1 →
        (∀ v : Fin kNew, core.D_loc.tree.parent (Sum.inl v) = some (Sum.inl u) → v.1 = l ∨ v.1 = r) ∧
        (∀ x : { x : V // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x },
          core.D_loc.tree.parent (Sum.inr x) = some (Sum.inl u) →
          ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid x.1 ∧ (S_base + bIdx = l ∨ S_base + bIdx = r)) := by
      intro l r hl hr hne_lr hpl hpr
      have hex_c : ∀ cU < localCap, st.locPar.getD cU localCap = u.1 →
          ∃ w : RefGraftLocV G VG D Tpref X kNew, w ∈ core.D_loc.tree.children (Sum.inl u) ∧
            ((∃ v : Fin kNew, w = Sum.inl v ∧ v.1 = cU) ∨
             (∃ bIdx < nBlk, ∃ b : V, ∃ hb : b ∈ blockages G VG D Tpref X,
               w = Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩ ∧ blkL.getD bIdx 0 = nid b ∧ cU = S_base + bIdx)) := by
        intro cU hcU hpU
        rcases hchild_of_par cU hcU hpU with ⟨v, rfl, hvp⟩ | ⟨bIdx, hbIdx, b, hbB, rfl, hbEq, hbp⟩
        · exact ⟨Sum.inl v, (core.D_loc.tree.mem_children_iff).mpr hvp, Or.inl ⟨v, rfl, rfl⟩⟩
        · exact ⟨Sum.inr ⟨b, b, hbB, AT.tree.ancestor_refl b⟩, (core.D_loc.tree.mem_children_iff).mpr hbp,
            Or.inr ⟨bIdx, hbIdx, b, hbB, rfl, hbEq, rfl⟩⟩
      obtain ⟨w1, hw1, hspec1⟩ := hex_c l hl hpl
      obtain ⟨w2, hw2, hspec2⟩ := hex_c r hr hpr
      have hw12 : w1 ≠ w2 := by
        intro heq; subst heq
        rcases hspec1 with ⟨v1, rfl, rfl⟩ | ⟨i1, hi1, b1, _, rfl, hb1, rfl⟩ <;>
          rcases hspec2 with ⟨v2, hE, rfl⟩ | ⟨i2, hi2, b2, _, hE, hb2, rfl⟩
        · exact hne_lr (congrArg Fin.val (Sum.inl.inj hE))
        · cases hE
        · cases hE
        · have hb_eq : b1 = b2 := congrArg Subtype.val (Sum.inr.inj hE)
          have hi_eq := hblk_idx_uniq i1 hi1 i2 hi2 (hb1.trans (hb_eq ▸ hb2.symm))
          exact hne_lr (by wr_omega)
      have hch_eq : core.D_loc.tree.children (Sum.inl u) = {w1, w2} := by
        have hsub : ({w1, w2} : Finset _) ⊆ core.D_loc.tree.children (Sum.inl u) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hw1
          · rw [Finset.mem_singleton.mp hw']; exact hw2
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw12]; exact core.hD_bin (Sum.inl u))).symm
      constructor
      · intro v hvp
        have hmem : Sum.inl v ∈ ({w1, w2} : Finset _) := hch_eq ▸ (core.D_loc.tree.mem_children_iff).mpr hvp
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · rcases hspec1 with ⟨v1, hw, rfl⟩ | ⟨_, _, _, _, hw, _, _⟩
          · rw [hw] at h1; exact Or.inl (congrArg Fin.val (Sum.inl.inj h1))
          · rw [hw] at h1; cases h1
        · rw [Finset.mem_singleton] at h2
          rcases hspec2 with ⟨v2, hw, rfl⟩ | ⟨_, _, _, _, hw, _, _⟩
          · rw [hw] at h2; exact Or.inr (congrArg Fin.val (Sum.inl.inj h2))
          · rw [hw] at h2; cases h2
      · intro x hxp
        obtain ⟨bIdx, hbIdx, hbEq, _⟩ := hpar_of_child_inr x hxp
        have hmem : Sum.inr x ∈ ({w1, w2} : Finset _) := hch_eq ▸ (core.D_loc.tree.mem_children_iff).mpr hxp
        refine ⟨bIdx, hbIdx, hbEq, ?_⟩
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · rcases hspec1 with ⟨_, hw, _⟩ | ⟨i1, hi1, b1, _, hw, hb1, rfl⟩
          · rw [hw] at h1; cases h1
          · rw [hw] at h1
            have hx_eq : x.1 = b1 := congrArg Subtype.val (Sum.inr.inj h1)
            have hi_eq := hblk_idx_uniq bIdx hbIdx i1 hi1 (hbEq.trans (hx_eq ▸ hb1.symm))
            exact Or.inl (by wr_omega)
        · rw [Finset.mem_singleton] at h2
          rcases hspec2 with ⟨_, hw, _⟩ | ⟨i2, hi2, b2, _, hw, hb2, rfl⟩
          · rw [hw] at h2; cases h2
          · rw [hw] at h2
            have hx_eq : x.1 = b2 := congrArg Subtype.val (Sum.inr.inj h2)
            have hi_eq := hblk_idx_uniq bIdx hbIdx i2 hi2 (hbEq.trans (hx_eq ▸ hb2.symm))
            exact Or.inr (by wr_omega)
    have hpar_nonroot_cn_range : ∀ e < cn.nCN,
        (∀ cid < p1.numComps, mX + e ≠ p2b.unitRoot.getD cid 0) →
        mX ≤ st.locPar.getD (mX + e) localCap ∧
        (st.locPar.getD (mX + e) localCap < mX + cn.nCN ∨ st.locPar.getD (mX + e) localCap = localCap) := by
      intro e he hnr
      rw [hpar_cn_eq e he hnr]
      obtain ⟨cid, hcid, C, k', hk', t, _, hC, hC_col, hC_unb, hke, htn⟩ := hcn_info e he
      by_cases hth : t = homeBag G VG D Tpref X C
      · rw [← hke, (p2b.hnode_par cid hcid C hC k' hk' t (by rw [hke]; exact htn)).1 hth]
        exact ⟨by wr_omega, Or.inr rfl⟩
      · have hne_r : t ≠ AT.tree.root := by
          intro hr; subst hr
          have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hC_col
          have hsp := (cn.hunb_chain_iff cid hcid C hC AT.tree.root).mp ⟨k', hk', by rw [hke]; exact htn⟩
          exact hth (AT.tree.ancestor_antisymm (AT.tree.root_ancestor _) (hhome_anc hcol hC_unb hsp.1 hsp.2))
        obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp (fun h => hne_r (AT.tree.parent_eq_none_iff.mp h))
        obtain ⟨kp, hkp_lt, _, hkp_p⟩ :=
          (p2b.hnode_par cid hcid C hC k' hk' t (by rw [hke]; exact htn)).2 p' hp' hth
        have := cn.hchain_lt cid hcid kp hkp_lt
        rw [← hke, hkp_p]; exact ⟨by wr_omega, Or.inl (by wr_omega)⟩
    have hpar_nonroot_blk_range : ∀ bIdx < nBlk,
        (∀ cid < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD cid 0) →
        mX ≤ st.locPar.getD (S_base + bIdx) localCap ∧
        (st.locPar.getD (S_base + bIdx) localCap < mX + cn.nCN ∨ st.locPar.getD (S_base + bIdx) localCap = localCap) := by
      intro bIdx hbIdx hnr
      rw [hpar_blk_eq bIdx hbIdx hnr]
      obtain ⟨b, _, hbEq⟩ := hblk_of_idx bIdx hbIdx
      rcases p2b.hblk_par bIdx hbIdx b hbEq with
        ⟨c', hc', _, _, _, kp, hkp_lt, _, _, _, hp_e⟩ | ⟨_, _, _, hp_l⟩
      · have := cn.hchain_lt c' hc' kp hkp_lt; rw [hp_e]; exact ⟨by wr_omega, Or.inl (by wr_omega)⟩
      · rw [hp_l]; exact ⟨by wr_omega, Or.inr rfl⟩
    have hpar_ge_mX_of_cn : ∀ e < cn.nCN, mX ≤ st.locPar.getD (mX + e) localCap := fun e he => by
      by_cases hrt : ∃ cid < p1.numComps, mX + e = p2b.unitRoot.getD cid 0
      · obtain ⟨cid, hcid, heq⟩ := hrt
        have := (hpar_unitRoot_mem cid hcid).1; rw [heq]; wr_omega
      · push Not at hrt; exact (hpar_nonroot_cn_range e he hrt).1
    have hpar_ge_mX_of_blk : ∀ bIdx < nBlk, mX ≤ st.locPar.getD (S_base + bIdx) localCap := fun bIdx hbIdx => by
      by_cases hrt : ∃ cid < p1.numComps, S_base + bIdx = p2b.unitRoot.getD cid 0
      · obtain ⟨cid, hcid, heq⟩ := hrt
        have := (hpar_unitRoot_mem cid hcid).1; rw [heq]; wr_omega
      · push Not at hrt; exact (hpar_nonroot_blk_range bIdx hbIdx hrt).1
    -- Split `u : Fin kNew` into the 3 disjoint ranges
    by_cases hu1 : u.1 < mX
    · -- Range 1: `u < mX`
      by_cases hcnt0 : p3a.leafCount.getD u.1 0 = 0
      · have hlr := core.hwt_lr_u u.1 (by wr_omega) (fun j _ hj => by intro h; subst h; wr_omega) (by wr_omega)
        have hdx := hst0_dx ⟨u.1, hu1⟩
        have hL_eq : st.locLeft.getD u.1 localCap = st0.locLeft.getD u.1 localCap := hlr.1
        have hR_eq : st.locRight.getD u.1 localCap = st0.locRight.getD u.1 localCap := hlr.2
        refine ⟨hL_eq ▸ hdx.2.2.2.2.2.1, hR_eq ▸ hdx.2.2.2.2.2.2.1,
          fun h1 h2 => by rw [hL_eq] at h1 ⊢; rw [hR_eq] at h2 ⊢; exact hdx.2.2.2.1 h1 h2, ?_, ?_, ?_⟩
        · intro cU hcU hlr_c
          have hcU_par : st.locPar.getD cU localCap = u.1 := by
            rcases hlr_c with rfl | rfl
            · obtain ⟨ch, hch_eq, hch_par⟩ := hdx.2.1 (hL_eq ▸ hcU)
              rw [hL_eq, ← hch_eq, hpar_dx_eq ch.1 ch.2]
              have := (hst0_dx ch).1; rw [hch_par] at this; exact this
            · obtain ⟨ch, hch_eq, hch_par⟩ := hdx.2.2.1 (hR_eq ▸ hcU)
              rw [hR_eq, ← hch_eq, hpar_dx_eq ch.1 ch.2]
              have := (hst0_dx ch).1; rw [hch_par] at this; exact this
          exact hchild_of_par cU hcU hcU_par
        · intro v hvp
          have hpv := hpar_of_child_inl v hvp
          by_cases hv1 : v.1 < mX
          · rw [hpar_dx_eq v.1 hv1] at hpv
            have hdv := (hst0_dx ⟨v.1, hv1⟩).1
            cases hpDX : DX.tree.parent ⟨v.1, hv1⟩ with
            | none => rw [hpDX] at hdv; rw [hdv] at hpv; wr_omega
            | some pDX =>
              rw [hpDX] at hdv; rw [hdv] at hpv
              have hp_eq : pDX = ⟨u.1, hu1⟩ := Fin.ext hpv
              rw [hL_eq, hR_eq]; exact hdx.2.2.2.2.1 ⟨v.1, hv1⟩ (hp_eq ▸ hpDX)
          · exfalso
            by_cases hv2 : v.1 < mX + cn.nCN
            · have := hpar_ge_mX_of_cn (v.1 - mX) (by wr_omega)
              rw [show mX + (v.1 - mX) = v.1 by wr_omega, hpv] at this; wr_omega
            · have hlt_s : v.1 - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
                rw [hsum_mX]; have := v.2; dsimp only [kNew] at this; wr_omega
              obtain ⟨j, hj_lt, hlo, hhi⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_s
              have hj_pos : 0 < p3a.leafCount.getD j 0 := by wr_omega
              obtain ⟨_, _, hflatJ, hp_uJ, _, _, _, _, _⟩ := core.hwt_done j hj_lt hj_pos
              by_cases hve : v.1 = st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)
              · rw [hve, hp_uJ] at hpv; subst hpv; wr_omega
              · have hv_mem : v.1 ∈ Finset.Ico (st0.nextFree + refGraftLeafCountSum p3a.leafCount j)
                    (st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)) := by
                  rw [Finset.mem_Ico]; wr_omega
                rcases (hflatJ.internal_children).2.2.1 v.1 hv_mem |>.2.2.2.2.2.2.2 with h1 | h2
                · rw [hpv] at h1; wr_omega
                · rw [hpv] at h2; have := (Finset.mem_Ico.mp h2).1; wr_omega
        · intro x hxp
          obtain ⟨bIdx, hbIdx, _, hp_b⟩ := hpar_of_child_inr x hxp
          have := hpar_ge_mX_of_blk bIdx hbIdx; wr_omega
      · have hu_pos : 0 < p3a.leafCount.getD u.1 0 := Nat.pos_of_ne_zero hcnt0
        obtain ⟨_, _, _, hp_uU, _, _, hl_u, hr_u, _⟩ := core.hwt_done u.1 hu1 hu_pos
        have huE_lt : st0.nextFree + refGraftLeafCountSum p3a.leafCount u.1 + (p3a.leafCount.getD u.1 0 - 1) < kNew := by
          have h1 := refGraftLeafCountSum_mono p3a.leafCount (Nat.succ_le_of_lt hu1)
          rw [refGraftLeafCountSum_succ] at h1; dsimp only [kNew]; wr_omega
        refine ⟨by rw [hl_u]; wr_omega, by rw [hr_u], fun _ h2 => absurd h2 (by rw [hr_u]; wr_omega), ?_, ?_, ?_⟩
        · intro cU hcU hlr
          rcases hlr with rfl | rfl
          · exact hchild_of_par _ hcU (by rw [hl_u]; exact hp_uU)
          · wr_omega
        · intro v hvp
          have hpv := hpar_of_child_inl v hvp
          by_cases hv1 : v.1 < mX
          · exfalso
            rw [hpar_dx_eq v.1 hv1] at hpv
            have hdv := (hst0_dx ⟨v.1, hv1⟩).1
            cases hpDX : DX.tree.parent ⟨v.1, hv1⟩ with
            | none => rw [hpDX] at hdv; rw [hdv] at hpv; wr_omega
            | some pDX =>
              rw [hpDX] at hdv; rw [hdv] at hpv
              have hp_eq : pDX = ⟨u.1, hu1⟩ := Fin.ext hpv
              have hB := p3a.hgroup_xsOf u.1 hu1 hu_pos
              have hch0 := (p3a.hleafOf_spec _ hB.1).1; rw [hB.2.1] at hch0
              have : (⟨v.1, hv1⟩ : Fin mX) ∈ DX.tree.children ⟨u.1, hu1⟩ := (DX.tree.mem_children_iff).mpr (hp_eq ▸ hpDX)
              rw [hch0] at this; exact Finset.notMem_empty _ this
          · by_cases hv2 : v.1 < mX + cn.nCN
            · exfalso; have := hpar_ge_mX_of_cn (v.1 - mX) (by wr_omega)
              rw [show mX + (v.1 - mX) = v.1 by wr_omega, hpv] at this; wr_omega
            · have hlt_s : v.1 - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
                rw [hsum_mX]; have := v.2; dsimp only [kNew] at this; wr_omega
              obtain ⟨j, hj_lt, hlo, hhi⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_s
              have hj_pos : 0 < p3a.leafCount.getD j 0 := by wr_omega
              obtain ⟨_, _, hflatJ, hp_uJ, _, _, _, _, _⟩ := core.hwt_done j hj_lt hj_pos
              by_cases hve : v.1 = st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)
              · rw [hve, hp_uJ] at hpv; subst hpv; left; rw [hl_u]; exact hve
              · exfalso
                have hv_mem : v.1 ∈ Finset.Ico (st0.nextFree + refGraftLeafCountSum p3a.leafCount j)
                    (st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)) := by
                  rw [Finset.mem_Ico]; wr_omega
                rcases (hflatJ.internal_children).2.2.1 v.1 hv_mem |>.2.2.2.2.2.2.2 with h1 | h2
                · rw [hpv] at h1; wr_omega
                · rw [hpv] at h2; have := (Finset.mem_Ico.mp h2).1; wr_omega
        · intro x hxp
          obtain ⟨bIdx, hbIdx, _, hp_b⟩ := hpar_of_child_inr x hxp
          have := hpar_ge_mX_of_blk bIdx hbIdx; wr_omega
    · by_cases hu2 : u.1 < mX + cn.nCN
      · -- Range 2: `mX ≤ u < mX + cn.nCN`
        wr_set e := u.1 - mX
        have he_lt : e < cn.nCN := by wr_omega
        have hu_eq : u.1 = mX + e := by wr_omega
        have hlr := core.hwt_lr_u u.1 (by wr_omega) (fun j hj _ => by wr_omega) (by wr_omega)
        have hhi := hst0_hi u.1 (by wr_omega) (by wr_omega)
        have hL_eq : st.locLeft.getD u.1 localCap = p2b.locLeft.getD (mX + e) localCap := by
          rw [hlr.1, hhi.2.1, hu_eq]
        have hR_eq : st.locRight.getD u.1 localCap = p2b.locRight.getD (mX + e) localCap := by
          rw [hlr.2, hhi.2.2.1, hu_eq]
        obtain ⟨cid, hcid, C, k', hk', t, hcid_eq, hC, hC_col, hC_unb, hke, htn⟩ := hcn_info e he_lt
        have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hC_col
        have hch_p2 := p2b.hnode_children cid hcid C hC k' hk' t (by rw [hke]; exact htn)
        rw [hke] at hch_p2
        have hlr_b := hp2b_lr_le e he_lt
        refine ⟨hL_eq ▸ hlr_b.1, hR_eq ▸ hlr_b.2,
          fun h1 h2 => by rw [hL_eq] at h1 ⊢; rw [hR_eq] at h2 ⊢; exact hch_p2.1 h1 h2, ?_, ?_, ?_⟩
        · intro cU hcU hlr_c
          rw [hL_eq, hR_eq] at hlr_c
          rcases (hch_p2.2 cU hcU).mp hlr_c with
            ⟨k2, hk2, ch, rfl, hch_nid, hch_par⟩ | ⟨bIdx, hbIdx, b, rfl, hbEq, hbA, hb_par⟩
          · wr_set e2 := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k2
            have he2_lt := cn.hchain_lt cid hcid k2 hk2
            have hsp := (cn.hunb_chain_iff cid hcid C hC t).mp ⟨k', hk', by rw [hke]; exact htn⟩
            have hch_ne_home : ch ≠ homeBag G VG D Tpref X C := by
              intro hhe; subst hhe
              have := AT.tree.depth_le_of_ancestor (hhome_anc hcol hC_unb hsp.1 hsp.2)
              have := AT.tree.depth_eq_succ_of_parent hch_par; wr_omega
            have he2_nr : ∀ c' < p1.numComps, mX + e2 ≠ p2b.unitRoot.getD c' 0 := by
              intro c' hc' heq
              rcases p1.hisUnb_bool c' hc' with hu' | hb'
              · obtain ⟨C', hC'⟩ := (p1.hisUnb_iff c' hc').mp hu'
                have hr' := p2b.hroot_unb c' hc' C' hC'
                have he'_eq : e2 = refGraftChainAt cn.cnNext (cn.compHead.getD c' 0) (cn.compCount.getD c' 0 - 1) := by
                  rw [hr'.1] at heq; wr_omega
                have hc_eq : cid = c' := by
                  have ho1 := cn.hchain_owner cid hcid k2 hk2
                  have ho2 := cn.hchain_owner c' hc' (cn.compCount.getD c' 0 - 1) (by have := cn.hunb_pos c' hc' C' hC'; wr_omega)
                  rw [← ho1]; dsimp only [e2] at he'_eq; rw [he'_eq, ho2]
                subst hc_eq
                have hC_eq : C = C' := by have := hC.symm.trans hC'; cases this; rfl
                subst hC_eq
                exact hch_ne_home (hnid_inj (hch_nid.symm.trans (by rw [he'_eq]; exact hr'.2.1)))
              · obtain ⟨b', hb'_eq, hbIdx', hbEq', _⟩ := (p1.hisUnb_zero_iff c' hc').mp hb'
                rw [(p2b.hroot_blk c' hc' b' hb'_eq _ hbIdx' hbEq').1] at heq; wr_omega
            obtain ⟨kp, hkp_lt, hkp_nid, hkp_par⟩ :=
              (p2b.hnode_par cid hcid C hC k2 hk2 ch hch_nid).2 t hch_par hch_ne_home
            have hkp_eq : kp = k' := hnode_inj_c cid hcid kp hkp_lt k' hk' (hkp_nid.trans (by rw [hke]; exact htn.symm))
            rw [hkp_eq, hke] at hkp_par
            exact hchild_of_par (mX + e2) hcU ((hpar_cn_eq e2 he2_lt he2_nr).trans (hkp_par.trans hu_eq.symm))
          · have hb_nr := hblk_assoc_not_root cid hcid C hC bIdx hbIdx b hbEq hbA
            have hp2_b : p2b.locPar.getD (S_base + bIdx) localCap = mX + e := by
              rcases p2b.hblk_par bIdx hbIdx b hbEq with
                ⟨c', hc', C', hC', hbA', kp, hkp_lt, p', hp'b, hkp_nid, hpar_eq⟩ | ⟨c', hc', hb'_eq, _⟩
              · have hc_eq : cid = c' :=
                  ((p1.hunb_blk_iff cid hcid C hC bIdx hbIdx b hbEq).mp hbA).symm.trans
                    ((p1.hunb_blk_iff c' hc' C' hC' bIdx hbIdx b hbEq).mp hbA')
                subst hc_eq
                have hp_eq : p' = t := Option.some.inj (hp'b.symm.trans hb_par)
                subst hp_eq
                have hkp_eq : kp = k' := hnode_inj_c cid hcid kp hkp_lt k' hk' (hkp_nid.trans (by rw [hke]; exact htn.symm))
                rw [hkp_eq, hke] at hpar_eq; exact hpar_eq
              · exact absurd (p2b.hroot_blk c' hc' b hb'_eq bIdx hbIdx hbEq).1.symm (hb_nr c' hc')
            exact hchild_of_par (S_base + bIdx) hcU ((hpar_blk_eq bIdx hbIdx hb_nr).trans (hp2_b.trans hu_eq.symm))
        · intro v hvp
          have hpv := hpar_of_child_inl v hvp
          have hv_ge : mX ≤ v.1 := by
            by_contra hlt; push Not at hlt
            rw [hpar_dx_eq v.1 hlt] at hpv
            have hdv := (hst0_dx ⟨v.1, hlt⟩).1
            cases hpDX : DX.tree.parent ⟨v.1, hlt⟩ with
            | none => rw [hpDX] at hdv; rw [hdv] at hpv; wr_omega
            | some pDX => rw [hpDX] at hdv; rw [hdv] at hpv; have := pDX.2; wr_omega
          have hv_lt : v.1 < mX + cn.nCN := by
            by_contra hge; push Not at hge
            have hlt_s : v.1 - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
              rw [hsum_mX]; have := v.2; dsimp only [kNew] at this; wr_omega
            obtain ⟨j, hj_lt, hlo, hhi⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_s
            have hj_pos : 0 < p3a.leafCount.getD j 0 := by wr_omega
            obtain ⟨_, _, hflatJ, hp_uJ, _, _, _, _, _⟩ := core.hwt_done j hj_lt hj_pos
            by_cases hve : v.1 = st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)
            · rw [hve, hp_uJ] at hpv; wr_omega
            · have hv_mem : v.1 ∈ Finset.Ico (st0.nextFree + refGraftLeafCountSum p3a.leafCount j)
                  (st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)) := by
                rw [Finset.mem_Ico]; wr_omega
              rcases (hflatJ.internal_children).2.2.1 v.1 hv_mem |>.2.2.2.2.2.2.2 with h1 | h2
              · rw [hpv] at h1; wr_omega
              · rw [hpv] at h2; have := (Finset.mem_Ico.mp h2).1; wr_omega
          wr_set e2 := v.1 - mX
          have he2_lt : e2 < cn.nCN := by wr_omega
          have hv_eq : v.1 = mX + e2 := by wr_omega
          have he2_nr : ∀ c' < p1.numComps, mX + e2 ≠ p2b.unitRoot.getD c' 0 := fun c' hc' heq => by
            have := (hpar_unitRoot_mem c' hc').1; rw [← heq, ← hv_eq, hpv] at this; wr_omega
          have hp2_e2 : p2b.locPar.getD (mX + e2) localCap = mX + e := by
            rw [← hpar_cn_eq e2 he2_lt he2_nr, ← hv_eq, hpv, hu_eq]
          obtain ⟨cid2, hc2_lt, C2, k2, hk2, ch, _, hC2, hC2_col, hC2_unb, hke2, hchn⟩ := hcn_info e2 he2_lt
          have hch_ne_h : ch ≠ homeBag G VG D Tpref X C2 := fun hhe => by
            have h1 := (p2b.hnode_par cid2 hc2_lt C2 hC2 k2 hk2 ch (by rw [hke2]; exact hchn)).1 hhe
            rw [hke2, hp2_e2] at h1; wr_omega
          have hch_ne_r : ch ≠ AT.tree.root := by
            intro hr; subst hr
            have hcol2 := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hC2_col
            have hsp := (cn.hunb_chain_iff cid2 hc2_lt C2 hC2 AT.tree.root).mp ⟨k2, hk2, by rw [hke2]; exact hchn⟩
            exact hch_ne_h (AT.tree.ancestor_antisymm (AT.tree.root_ancestor _) (hhome_anc hcol2 hC2_unb hsp.1 hsp.2))
          obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp (fun h => hch_ne_r (AT.tree.parent_eq_none_iff.mp h))
          obtain ⟨kp, hkp_lt, hkp_nid, hkp_par⟩ :=
            (p2b.hnode_par cid2 hc2_lt C2 hC2 k2 hk2 ch (by rw [hke2]; exact hchn)).2 p' hp' hch_ne_h
          rw [hke2, hp2_e2] at hkp_par
          have he_kp : e = refGraftChainAt cn.cnNext (cn.compHead.getD cid2 0) kp := by wr_omega
          have hc_eq : cid = cid2 := by rw [hcid_eq, he_kp, cn.hchain_owner cid2 hc2_lt kp hkp_lt]
          subst hc_eq
          have hp'_eq : p' = t := hnid_inj (hkp_nid.symm.trans (by rw [← he_kp]; exact htn))
          subst hp'_eq
          rw [hL_eq, hR_eq]
          exact (hch_p2.2 v.1 (by wr_omega)).mpr (Or.inl ⟨k2, hk2, ch, by rw [hv_eq, hke2], by rw [hke2]; exact hchn, hp'⟩)
        · intro x hxp
          obtain ⟨bIdx, hbIdx, hbEq, hp_b⟩ := hpar_of_child_inr x hxp
          have hb_nr : ∀ c' < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD c' 0 := fun c' hc' heq => by
            have := (hpar_unitRoot_mem c' hc').1; rw [← heq, hp_b] at this; wr_omega
          have hp2_b : p2b.locPar.getD (S_base + bIdx) localCap = mX + e := by
            rw [← hpar_blk_eq bIdx hbIdx hb_nr, hp_b, hu_eq]
          rcases p2b.hblk_par bIdx hbIdx x.1 hbEq with
            ⟨c', hc', C', hC', hbA', kp, hkp_lt, p', hp'b, hkp_nid, hpar_eq⟩ | ⟨_, _, _, hp_loc⟩
          · rw [hp2_b] at hpar_eq
            have he_kp : e = refGraftChainAt cn.cnNext (cn.compHead.getD c' 0) kp := by wr_omega
            have hc_eq : cid = c' := by rw [hcid_eq, he_kp, cn.hchain_owner c' hc' kp hkp_lt]
            subst hc_eq
            have hC_eq : C = C' := by have := hC.symm.trans hC'; cases this; rfl
            subst hC_eq
            have hp'_eq : p' = t := hnid_inj (hkp_nid.symm.trans (by rw [← he_kp]; exact htn))
            subst hp'_eq
            refine ⟨bIdx, hbIdx, hbEq, ?_⟩
            rw [hL_eq, hR_eq]
            exact (hch_p2.2 (S_base + bIdx) (by wr_omega)).mpr (Or.inr ⟨bIdx, hbIdx, x.1, rfl, hbEq, hbA', hp'b⟩)
          · rw [hp2_b] at hp_loc; wr_omega
      · -- Range 3: `mX + cn.nCN ≤ u < kNew`
        have hlt_s : u.1 - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
          rw [hsum_mX]; have := u.2; dsimp only [kNew] at this; wr_omega
        obtain ⟨j, hj_lt, hlo, hhi⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_s
        have hj_pos : 0 < p3a.leafCount.getD j 0 := by wr_omega
        obtain ⟨rootJ, hrootJ_lt, hflatJ, _, hl_uJ, hr_uJ, _, _, _⟩ := core.hwt_done j hj_lt hj_pos
        by_cases hue : u.1 = st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)
        · have hL_eq : st.locLeft.getD u.1 localCap = rootJ := hue ▸ hl_uJ
          have hR_eq : st.locRight.getD u.1 localCap = localCap := hue ▸ hr_uJ
          have hpar_rJ : st.locPar.getD rootJ localCap = u.1 := (hflatJ.internal_children).2.1.trans hue.symm
          have huniq_rJ : ∀ cU < localCap, st.locPar.getD cU localCap = u.1 → cU = rootJ := by
            intro cU hcU hpcU
            have hmem_j : cU ∈ Finset.Ico (st0.nextFree + refGraftLeafCountSum p3a.leafCount j)
                  (st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)) ∨
                cU ∈ ((refGraftWeightedLTree (fun c => p2b.unitWeight.getD c 0)
                  (refGraftLeafComps p3a.targetLeaf p1.numComps j)
                  (List.ne_nil_of_length_pos (by rw [← p3a.hgroup_cnt j hj_lt]; exact hj_pos))).map (fun c => p2b.unitRoot.getD c 0)).leaves := by
              by_cases hrt : ∃ cid' < p1.numComps, cU = p2b.unitRoot.getD cid' 0
              · obtain ⟨cid', hcid', hEq⟩ := hrt
                wr_set j' := p3a.targetLeaf.getD cid' 0
                have hj'_lt : j' < mX := htgt_lt cid' hcid'
                have hj'_eq : j' = j := by
                  by_contra hne_jj
                  have h1 := hpar_unitRoot_mem cid' hcid'; rw [← hEq, hpcU] at h1
                  have hu_j : u.1 ∈ Finset.Ico (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j)
                      (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j + p3a.leafCount.getD j 0) :=
                    Finset.mem_Ico.mpr ⟨by wr_omega, by wr_omega⟩
                  have hu_j' : u.1 ∈ Finset.Ico (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j')
                      (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j' + p3a.leafCount.getD j' 0) :=
                    Finset.mem_Ico.mpr h1
                  exact Finset.disjoint_left.mp
                    (refGraftLeafCountSum_Ico_disjoint p3a.leafCount (mX + cn.nCN) hne_jj) hu_j' hu_j
                right
                rw [hEq, LTree.leaves_map, List.mem_map]
                refine ⟨cid', ?_, rfl⟩
                have hpos_c : ∀ c ∈ refGraftLeafComps p3a.targetLeaf p1.numComps j, 1 ≤ p2b.unitWeight.getD c 0 := by
                  intro c hc
                  have hclt := (refGraftLeafComps_mem_iff .. |>.mp hc).1
                  rw [p2b.hweight_eq c hclt]
                  cases (p1.eUnit ⟨c, hclt⟩).1 with
                  | unblocked C' => exact D.tree.one_le_height (homeBag G VG D Tpref X C')
                  | blocked b' => exact D.tree.one_le_height b'
                exact (refGraftWeightedLTree_spec _ _ _ hpos_c).1.mem_iff.mpr
                  ((refGraftLeafComps_mem_iff ..).mpr ⟨hcid', hj'_eq⟩)
              · push Not at hrt
                have hcU_ge : mX + cn.nCN ≤ cU := by
                  by_contra hlt; push Not at hlt
                  by_cases h1 : cU < mX
                  · rw [hpar_dx_eq cU h1] at hpcU
                    have hdx := (hst0_dx ⟨cU, h1⟩).1
                    cases hpDX : DX.tree.parent ⟨cU, h1⟩ with
                    | none => rw [hpDX] at hdx; rw [hdx] at hpcU; wr_omega
                    | some pDX => rw [hpDX] at hdx; rw [hdx] at hpcU; have := pDX.2; wr_omega
                  · have hr := (hpar_nonroot_cn_range (cU - mX) (by wr_omega)
                      (fun c' hc' => by convert hrt c' hc' using 1; wr_omega)).2
                    rw [show mX + (cU - mX) = cU by wr_omega, hpcU] at hr; have := u.2; wr_omega
                have hcU_lt : cU < kNew := by
                  by_contra hge; push Not at hge
                  by_cases hcs : cU < S_base
                  · have h1 := core.hwt_par_u cU hcU (fun c' hc' _ => hrt c' hc') (by wr_omega)
                    have h2 := (hst0_hi cU hcU (by wr_omega)).1
                    have h3 := (p2b.hint_untouched cU (by wr_omega) hcs).1
                    rw [h1, h2, h3] at hpcU; have := u.2; wr_omega
                  · have hr := (hpar_nonroot_blk_range (cU - S_base) (by wr_omega)
                      (fun c' hc' => by convert hrt c' hc' using 1; wr_omega)).2
                    rw [show S_base + (cU - S_base) = cU by wr_omega, hpcU] at hr; have := u.2; wr_omega
                have hlt_s' : cU - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
                  rw [hsum_mX]; dsimp only [kNew] at hcU_lt; wr_omega
                obtain ⟨j', hj'_lt, hlo', hhi'⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_s'
                have hj'_pos : 0 < p3a.leafCount.getD j' 0 := by wr_omega
                obtain ⟨_, _, hflatJ', hp_u', _, _, _, _, _⟩ := core.hwt_done j' hj'_lt hj'_pos
                have hcU_ne_uE : cU ≠ st0.nextFree + refGraftLeafCountSum p3a.leafCount j' + (p3a.leafCount.getD j' 0 - 1) := by
                  intro he; rw [he, hp_u'] at hpcU; wr_omega
                have hcU_mem' : cU ∈ Finset.Ico (st0.nextFree + refGraftLeafCountSum p3a.leafCount j')
                    (st0.nextFree + refGraftLeafCountSum p3a.leafCount j' + (p3a.leafCount.getD j' 0 - 1)) := by
                  rw [Finset.mem_Ico]; wr_omega
                have hj'_eq : j' = j := by
                  by_contra hne_jj
                  have hu_j : u.1 ∈ Finset.Ico (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j)
                      (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j + p3a.leafCount.getD j 0) :=
                    Finset.mem_Ico.mpr ⟨by wr_omega, by wr_omega⟩
                  have hu_j' : u.1 ∈ Finset.Ico (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j')
                      (mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j' + p3a.leafCount.getD j' 0) := by
                    rcases (hflatJ'.internal_children).2.2.1 cU hcU_mem' |>.2.2.2.2.2.2.2 with hp1 | hp2
                    · rw [hpcU, hst0_nf] at hp1; exact Finset.mem_Ico.mpr ⟨by wr_omega, by wr_omega⟩
                    · have hI := Finset.mem_Ico.mp hp2; rw [hpcU, hst0_nf] at hI; exact Finset.mem_Ico.mpr ⟨hI.1, by wr_omega⟩
                  exact Finset.disjoint_left.mp
                    (refGraftLeafCountSum_Ico_disjoint p3a.leafCount (mX + cn.nCN) hne_jj) hu_j' hu_j
                subst hj'_eq; exact Or.inl hcU_mem'
            exact hflatJ.par_eq_expPar_eq_root (by simp [Finset.mem_Ico]) cU hmem_j (hpcU.trans hue)
          refine ⟨by wr_omega, by wr_omega, fun _ h2 => absurd h2 (by wr_omega), ?_, ?_, ?_⟩
          · intro cU hcU hlr
            rcases hlr with rfl | rfl
            · exact hchild_of_par _ hcU (hL_eq ▸ hpar_rJ)
            · wr_omega
          · intro v hvp; left; rw [hL_eq]; exact huniq_rJ v.1 (by wr_omega) (hpar_of_child_inl v hvp)
          · intro x hxp
            obtain ⟨bIdx, hbIdx, hbEq, hp_b⟩ := hpar_of_child_inr x hxp
            exact ⟨bIdx, hbIdx, hbEq, Or.inl (by rw [hL_eq]; exact huniq_rJ (S_base + bIdx) (by wr_omega) hp_b)⟩
        · -- Internal node of `ltJ`: both children `< localCap` and distinct → binary gives converse!
          have hu_mem : u.1 ∈ Finset.Ico (st0.nextFree + refGraftLeafCountSum p3a.leafCount j)
              (st0.nextFree + refGraftLeafCountSum p3a.leafCount j + (p3a.leafCount.getD j 0 - 1)) := by
            rw [Finset.mem_Ico]; wr_omega
          obtain ⟨hl_lt, hr_lt, hne_lr, hpl, hpr, _, _, _⟩ := (hflatJ.internal_children).2.2.1 u.1 hu_mem
          obtain ⟨hcv1, hcv2⟩ := hconv_of_two _ _ hl_lt hr_lt hne_lr hpl hpr
          refine ⟨le_of_lt hl_lt, le_of_lt hr_lt, fun _ _ => hne_lr, ?_, hcv1, hcv2⟩
          intro cU hcU hlr
          rcases hlr with rfl | rfl
          · exact hchild_of_par _ hcU hpl
          · exact hchild_of_par _ hcU hpr
  · -- `hbag_new`
    intro u
    by_cases hu1 : u.1 < mX
    · have hbu := core.hwt_bag_u u.1 (by wr_omega) (by wr_omega)
      have hdx := hst0_dx ⟨u.1, hu1⟩
      have hbag_u : core.D_loc.bag (Sum.inl u) = DX.bag ⟨u.1, hu1⟩ := by
        rw [core.hD_bag_inl, hbu.2, hdx.2.2.2.2.2.2.2.2.2, hbu.1, hdx.2.2.2.2.2.2.2.1]
        exact refGraft_encodeBagRow_take_toFinset
      rw [hbag_u]
      exact ⟨hbu.1.trans hdx.2.2.2.2.2.2.2.1, hdx.2.2.2.2.2.2.2.2.1, hbu.2.trans hdx.2.2.2.2.2.2.2.2.2⟩
    · by_cases hu2 : u.1 < mX + cn.nCN
      · wr_set e := u.1 - mX
        have he_lt : e < cn.nCN := by wr_omega
        have hu_eq : u.1 = mX + e := by wr_omega
        obtain ⟨cid, hcid, C, k', hk', t, _, hC, _, _, hke, htn⟩ := hcn_info e he_lt
        have hbu := core.hwt_bag_u u.1 (by wr_omega) (by wr_omega)
        have hhi := hst0_hi u.1 (by wr_omega) (by wr_omega)
        have hnb := p2b.hnode_bag cid hcid C hC k' hk' t (by rw [hke]; exact htn)
        rw [hke] at hnb
        have hcard_le : (compBag G VG D Tpref X C t).card ≤ B := by
          have hlen_enc : (encodeBagRow B (compBag G VG D Tpref X C t)).length = B := by
            rw [← hnb.2]; exact flatRow_length p2b.hbag_len (by wr_omega)
          unfold encodeBagRow at hlen_enc
          rw [List.length_append, Finset.length_sort, List.length_replicate] at hlen_enc; wr_omega
        have hbag_u : core.D_loc.bag (Sum.inl u) = compBag G VG D Tpref X C t := by
          rw [core.hD_bag_inl, hbu.2, hhi.2.2.2.2, hbu.1, hhi.2.2.2.1, hu_eq, hnb.2, hnb.1]
          exact refGraft_encodeBagRow_take_toFinset
        rw [hbag_u]
        exact ⟨by rw [hbu.1, hhi.2.2.2.1, hu_eq, hnb.1], hcard_le, by rw [hbu.2, hhi.2.2.2.2, hu_eq, hnb.2]⟩
      · have hlt_s : u.1 - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
          rw [hsum_mX]; have := u.2; dsimp only [kNew] at this; wr_omega
        obtain ⟨j, hj_lt, hlo, hhi⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_s
        have hj_pos : 0 < p3a.leafCount.getD j 0 := by wr_omega
        obtain ⟨_, _, _, _, _, _, _, _, hbagJ⟩ := core.hwt_done j hj_lt hj_pos
        have hb := hbagJ u.1 (by rw [hst0_nf]; wr_omega)
        have hdx := hst0_dx ⟨j, hj_lt⟩
        have hbag_u : core.D_loc.bag (Sum.inl u) = DX.bag ⟨j, hj_lt⟩ := by
          rw [core.hD_bag_inl, hb.2, hdx.2.2.2.2.2.2.2.2.2, hb.1, hdx.2.2.2.2.2.2.2.1]
          exact refGraft_encodeBagRow_take_toFinset
        rw [hbag_u]
        exact ⟨hb.1.trans hdx.2.2.2.2.2.2.2.1, hdx.2.2.2.2.2.2.2.2.1, hb.2.trans hdx.2.2.2.2.2.2.2.2.2⟩
  · -- `hadh_blk`
    intro b hb
    obtain ⟨bIdx, hbIdx, hbEq⟩ := hblk_idx_ex b hb
    have hpb_lt := hpar_blk_lt_kNew b hb bIdx hbIdx hbEq
    wr_set p : Fin kNew := ⟨st.locPar.getD (S_base + bIdx) localCap, hpb_lt⟩
    have hpar_eq : core.D_loc.tree.parent (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = some (Sum.inl p) := by
      rw [core.hD_par_blk b hb bIdx hbIdx hbEq, dite_eq_left hpb_lt]
    dsimp only [RootedTD.adhesion]; rw [hpar_eq]; dsimp only; rw [core.hD_bag_inr]
    rcases p2b.hblk_par bIdx hbIdx b hbEq with
      ⟨cid, hcid, C, hC, hbA, kp, hkp_lt, pW, hpWb, hkp_nid, hp2_par⟩ |
      ⟨cid, hcid, hb_eq, _⟩
    · have hnr := hblk_assoc_not_root cid hcid C hC bIdx hbIdx b hbEq hbA
      have hp_eq : p.1 = mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) kp :=
        (hpar_blk_eq bIdx hbIdx hnr).trans hp2_par
      have he_lt := cn.hchain_lt cid hcid kp hkp_lt
      have hbu := core.hwt_bag_u p.1 (by wr_omega) (by wr_omega)
      have hhi := hst0_hi p.1 (by wr_omega) (by wr_omega)
      have hnb := p2b.hnode_bag cid hcid C hC kp hkp_lt pW hkp_nid
      have hbag_p : core.D_loc.bag (Sum.inl p) = compBag G VG D Tpref X C pW := by
        rw [core.hD_bag_inl, hbu.2, hhi.2.2.2.2, hbu.1, hhi.2.2.2.1, hp_eq, hnb.2, hnb.1]
        exact refGraft_encodeBagRow_take_toFinset
      have hCm : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
        have hm := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hm
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
        rcases hm with ⟨C', hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'
        · cases hE
      have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hCm.1
      rw [hbag_p]
      have := refGraft_blk_adh_eq_inter_compBag hAT.1 hpref hne hmin hcol hCm.2 hbA hpWb
      simpa [RootedTD.adhesion, hpWb] using this
    · wr_set j : Fin mX := ⟨p3a.targetLeaf.getD cid 0, htgt_lt cid hcid⟩
      have hj_pos : 0 < p3a.leafCount.getD j.1 0 := by
        rw [p3a.hgroup_cnt j.1 j.2]
        exact List.length_pos_iff_exists_mem.mpr ⟨cid, (refGraftLeafComps_mem_iff ..).mpr ⟨hcid, rfl⟩⟩
      obtain ⟨_, _, _, _, _, _, _, _, hbagJ⟩ := core.hwt_done j.1 j.2 hj_pos
      have hr_eq := (p2b.hroot_blk cid hcid b hb_eq bIdx hbIdx hbEq).1
      have hp_in_j := hpar_unitRoot_mem cid hcid
      rw [hr_eq] at hp_in_j
      have hbag_p : core.D_loc.bag (Sum.inl p) = DX.bag j := by
        have hbg := hbagJ p.1 (by rw [hst0_nf]; exact hp_in_j)
        have hdx := hst0_dx j
        rw [core.hD_bag_inl, hbg.2, hdx.2.2.2.2.2.2.2.2.2, hbg.1, hdx.2.2.2.2.2.2.2.1]
        exact refGraft_encodeBagRow_take_toFinset
      have hDX_j_eq : DX.bag j = D.bag b ∩ X := by
        have hIf : refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1 ∈ refGraftAllIfaces G VG D Tpref X :=
          Finset.mem_image.mpr ⟨_, (p1.eUnit ⟨cid, hcid⟩).2, rfl⟩
        have hsp := (p3a.hleafOf_spec _ hIf).2
        have hj_eq : j = p3a.leafOf (refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1) :=
          Fin.ext (p3a.htgt_eq cid hcid)
        rw [hj_eq, hsp, hb_eq]; rfl
      have hadhX : D.adhesion b ⊆ X := by
        have hm := (p1.eUnit ⟨cid, hcid⟩).2; rw [hb_eq] at hm
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
        rcases hm with ⟨_, _, hE⟩ | ⟨_, hb'', hE⟩; · cases hE
        · cases hE; exact hb''.2
      have hbx_eq : D.bag b ∩ X = D.adhesion b := refGraft_blk_bag_inter_X_eq_adh hAT.1 hpref hmin hb hadhX
      rw [hbag_p, hDX_j_eq, hbx_eq]
      exact Finset.inter_eq_right.mpr (D.adhesion_subset_bag b)

end RefGraftPhase3bSpec

end MinorDecomp.Dyn
