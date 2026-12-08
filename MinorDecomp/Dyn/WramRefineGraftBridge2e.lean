module

public import MinorDecomp.Dyn.WramRefineGraftBridge2d

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b-2 Full Component-Trees Builder Bridge (`WramRefineGraftBridge2e`)

Proves `refGraft_buildCompTrees_spec`, bridging `refGraftBuildCompTreesModel` over all
components `cid < numComps` to `RefGraftPhase2bOut`: proves `RefGraftOneCompValid` for every
`cid < numComps`, restoration of `inF`, exact `unitWeight = refGraftUnitHeight`, exact
`unitRoot`, and exact local-tree encoding of every unblocked component and blockage sentinel.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section RefGraftBuildCompTreesBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full Phase 2b-2 semantic theorem: running `refGraftBuildCompTreesModel` on initialized local
arrays (`locPar/Left/Right = replicate localCap localCap`, `locBL = replicate localCap 0`,
`locBag = replicate (localCap * B) 0`, `xBagLen = replicate maxNodes 0`,
`xBag = replicate (maxNodes * B) 0`) satisfies `RefGraftOneCompValid` for every `cid < numComps`,
restores `inF`, and produces a valid `RefGraftPhase2bOut`. -/
noncomputable def refGraft_buildCompTrees_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes mX S_base localCap : ℕ} {nid : V → ℕ}
    {leftL rightL blL bagFlat heightL inFL inXL blkL ifaceLen ifaceFlat unitRoot0 unitWeight0 : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap) (hVGn : ∀ v ∈ VG, v < n)
    (hleft : ∀ x : V, leftL.getD (nid x) cap < cap → ∃ ch : V, nid ch = leftL.getD (nid x) cap ∧ AT.tree.parent ch = some x)
    (hright : ∀ x : V, rightL.getD (nid x) cap < cap → ∃ ch : V, nid ch = rightL.getD (nid x) cap ∧ AT.tree.parent ch = some x)
    (hdisj : ∀ x : V, leftL.getD (nid x) cap < cap → rightL.getD (nid x) cap < cap →
      leftL.getD (nid x) cap ≠ rightL.getD (nid x) cap)
    (hch : ∀ x ch : V, AT.tree.parent ch = some x → nid ch = leftL.getD (nid x) cap ∨ nid ch = rightL.getD (nid x) cap)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hheight : ∀ x : V, heightL.getD (nid x) 0 = AT.tree.height x)
    (hinF_len : inFL.length = cap)
    (hinF : ∀ x : V, inFL.getD (nid x) 0 = if x ∈ exploration G VG AT.toRootedTD Tpref X then 1 else 0)
    (hinX_len : inXL.length = n)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hblk_len : nBlk ≤ blkL.length)
    (hblk_mem : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, blkL.getD bIdx 0 = nid b)
    (_hblk_surj : ∀ b ∈ blockages G VG AT.toRootedTD Tpref X, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (_hif_len : ifaceLen.length = p1.numComps) (_hif_flat : ifaceFlat.length = p1.numComps * B)
    (hif_spec : ∀ cid (hcid : cid < p1.numComps),
      let I := refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1
      ifaceLen.getD cid 0 = I.card ∧ I.card ≤ B ∧
      (flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0) = I.sort (· ≤ ·))
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (hmax : nTot * B ≤ maxNodes)
    (hS_base : mX + cn.nCN ≤ S_base) (hlocalCap : S_base + nBlk ≤ localCap)
    (hB_pos : 0 < B)
    (hur0 : unitRoot0.length = p1.numComps) (huw0 : unitWeight0.length = p1.numComps) :
    let st0 : RefGraftLocState :=
      (List.replicate localCap localCap, List.replicate localCap localCap, List.replicate localCap localCap,
       List.replicate localCap 0, List.replicate (localCap * B) 0,
       List.replicate maxNodes 0, List.replicate (maxNodes * B) 0)
    let os0 : RefGraftOuterState := (inFL, st0, unitRoot0, unitWeight0)
    let isUnbT := p1.isUnb.take p1.numComps
    let blkOfT := p1.blkOfCid.take p1.numComps
    let rFin := refGraftBuildCompTreesModel cap mX S_base localCap B p1.numV
      cn.cnNode cn.cnNext leftL rightL blL bagFlat heightL inXL p1.inBlk p1.mapV p1.compId
      ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount p1.numComps os0
    { out : RefGraftPhase2bOut G VG AT Tpref X n B cap nTot nBlk maxNodes mX S_base localCap nid blkL p1 cn //
      rFin.1 = inFL ∧
      out.locPar = rFin.2.1.1 ∧ out.locLeft = rFin.2.1.2.1 ∧ out.locRight = rFin.2.1.2.2.1 ∧
      out.locBL = rFin.2.1.2.2.2.1 ∧ out.locBag = rFin.2.1.2.2.2.2.1 ∧
      out.unitRoot = rFin.2.2.1 ∧ out.unitWeight = rFin.2.2.2 ∧
      (∀ cid < p1.numComps,
        let os := refGraftBuildCompTreesModel cap mX S_base localCap B p1.numV
          cn.cnNode cn.cnNext leftL rightL blL bagFlat heightL inXL p1.inBlk p1.mapV p1.compId
          ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount cid os0
        RefGraftOneCompValid cap mX S_base localCap B p1.numV maxNodes p1.numComps cid
          cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL p1.inBlk p1.mapV p1.compId
          ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount os ∧
        cn.compCount.getD cid 0 ≤ maxNodes) } := by
  wr_set D := AT.toRootedTD
  wr_set F := exploration G VG D Tpref X
  wr_set N_H := p1.numV + nBlk
  wr_set st0 : RefGraftLocState :=
    (List.replicate localCap localCap, List.replicate localCap localCap, List.replicate localCap localCap,
     List.replicate localCap 0, List.replicate (localCap * B) 0,
     List.replicate maxNodes 0, List.replicate (maxNodes * B) 0)
  wr_set os0 : RefGraftOuterState := (inFL, st0, unitRoot0, unitWeight0)
  wr_set isUnbT := p1.isUnb.take p1.numComps
  wr_set blkOfT := p1.blkOfCid.take p1.numComps
  have hisU_get : ∀ cid < p1.numComps, isUnbT.getD cid 0 = p1.isUnb.getD cid 0 := fun cid hcid => by
    dsimp only [isUnbT]
    have hlt1 : cid < (p1.isUnb.take p1.numComps).length := by rw [List.length_take, p1.hisUnb_len]; have := p1.hnumComps_le; wr_omega
    have hlt2 : cid < p1.isUnb.length := by rw [p1.hisUnb_len]; have := p1.hnumComps_le; wr_omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, ← List.getD_eq_getElem _ _ hlt2]
  have hblkOf_get : ∀ cid < p1.numComps, blkOfT.getD cid 0 = p1.blkOfCid.getD cid 0 := fun cid hcid => by
    dsimp only [blkOfT]
    have hlt1 : cid < (p1.blkOfCid.take p1.numComps).length := by rw [List.length_take, p1.hblkOfCid_len]; have := p1.hnumComps_le; wr_omega
    have hlt2 : cid < p1.blkOfCid.length := by rw [p1.hblkOfCid_len]; have := p1.hnumComps_le; wr_omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, ← List.getD_eq_getElem _ _ hlt2]
  have hcomp_get0 : ∀ u < N_H, p1.compId.getD u 0 = p1.compId.getD u N_H := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu),
      List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu)]
  have hexp_len : nTot ≤ p1.expOrd.length := by
    by_contra hlt_l
    have h1 : (p1.expOrd.take nTot).length < nTot := by rw [List.length_take]; wr_omega
    have hcard : (p1.expOrd.take nTot).toFinset.card = F.card := by
      have hset : (p1.expOrd.take nTot).toFinset = F.image nid := by
        ext s; simp only [List.mem_toFinset, p1.hexp_mem, Finset.mem_image, eq_comm]; rfl
      rw [hset, Finset.card_image_of_injective F hinj]
    rw [List.toFinset_card_of_nodup p1.hexp_nd, ← p1.hnTot] at hcard; wr_omega
  have hexp_in : ∀ i < nTot, ∃ x ∈ F, p1.expOrd.getD i 0 = nid x := fun i hi => by
    have hmem : p1.expOrd.getD i 0 ∈ p1.expOrd.take nTot := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hi' : i < (p1.expOrd.take nTot).length := by rw [List.length_take]; wr_omega
      have : (p1.expOrd.take nTot)[i]'hi' = p1.expOrd[i]'(by wr_omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem hi'
    obtain ⟨x, hxF, hx⟩ := (p1.hexp_mem _).mp hmem
    exact ⟨x, hxF, hx.symm⟩
  have hcnNode_inF : ∀ e < cn.nCN, ∃ t ∈ F, cn.cnNode.getD e 0 = nid t := fun e he => by
    obtain ⟨hi, heq⟩ := cn.hchain_expIdx_lt e he
    obtain ⟨t, htF, ht_eq⟩ := hexp_in _ hi
    exact ⟨t, htF, heq.trans ht_eq⟩
  have hcnNode_inj : ∀ cid < p1.numComps, ∀ k₁ k₂, k₁ < cn.compCount.getD cid 0 → k₂ < cn.compCount.getD cid 0 →
      cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₁) 0 =
        cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₂) 0 → k₁ = k₂ := by
    intro cid hcid k₁ k₂ hk1 hk2 hEq
    by_contra hne
    have he1 := cn.hchain_lt cid hcid k₁ hk1
    have he2 := cn.hchain_lt cid hcid k₂ hk2
    obtain ⟨hi1, heq1⟩ := cn.hchain_expIdx_lt _ he1
    obtain ⟨hi2, heq2⟩ := cn.hchain_expIdx_lt _ he2
    have hnd_inj := List.nodup_iff_injective_getElem.mp p1.hexp_nd
    have hget : (p1.expOrd.take nTot)[cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₁)]'(by rw [List.length_take]; wr_omega) =
        (p1.expOrd.take nTot)[cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₂)]'(by rw [List.length_take]; wr_omega) := by
      rw [List.getElem_take, List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega),
        ← heq1, ← heq2, hEq]
    have hidx_eq : cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₁) =
        cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₂) :=
      congrArg Fin.val (hnd_inj
        (a₁ := ⟨cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₁), by rw [List.length_take]; wr_omega⟩)
        (a₂ := ⟨cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k₂), by rw [List.length_take]; wr_omega⟩) hget)
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · have := cn.hchain_strictDec cid hcid k₁ k₂ hlt' hk2; wr_omega
    · have := cn.hchain_strictDec cid hcid k₂ k₁ hgt' hk1; wr_omega
  -- Helper: flatRow of replicate (L * B) 0 is replicate B 0
  have hflatRow_rep0 : ∀ (L u : ℕ), u < L → flatRow (List.replicate (L * B) 0) B u = List.replicate B 0 := by
    intro L u hu
    unfold flatRow
    rw [List.drop_replicate, List.take_replicate]
    have h1 : u * B + B ≤ L * B := by
      have : (u + 1) * B ≤ L * B := Nat.mul_le_mul_right B hu
      have : (u + 1) * B = u * B + B := by ring
      wr_omega
    rw [Nat.min_eq_left (by wr_omega)]
  -- Helper: for an unblocked C, every entry in `cn` has `C` collected & unblocked
  have hC_props : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
      IsCollectedComp G VG D Tpref X C ∧ IsUnblocked G VG D Tpref X C := by
    intro cid hcid C hC
    have hmem := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hmem
    rcases Finset.mem_union.mp hmem with hL | hR
    · obtain ⟨C', hC', hEq⟩ := Finset.mem_image.mp hL
      have : C' = C := RefGraftUnit.unblocked.inj hEq; subst this
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC'
      exact ⟨(mem_collectedComps_iff hAT.1 hpref hne hmin).mp h1, h2⟩
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
  -- Outer induction over cid ≤ p1.numComps
  have hOuter : ∀ m (hm : m ≤ p1.numComps),
      let os := refGraftBuildCompTreesModel cap mX S_base localCap B p1.numV
        cn.cnNode cn.cnNext leftL rightL blL bagFlat heightL inXL p1.inBlk p1.mapV p1.compId
        ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount m os0
      os.1 = inFL ∧
      os.2.1.1.length = localCap ∧ os.2.1.2.1.length = localCap ∧ os.2.1.2.2.1.length = localCap ∧
      os.2.1.2.2.2.1.length = localCap ∧ os.2.1.2.2.2.2.1.length = localCap * B ∧
      os.2.1.2.2.2.2.2.1.length = maxNodes ∧ os.2.1.2.2.2.2.2.2.length = maxNodes * B ∧
      os.2.2.1.length = p1.numComps ∧ os.2.2.2.length = p1.numComps ∧
      -- Validity for all cid < m:
      (∀ cid < m,
        let os_c := refGraftBuildCompTreesModel cap mX S_base localCap B p1.numV
          cn.cnNode cn.cnNext leftL rightL blL bagFlat heightL inXL p1.inBlk p1.mapV p1.compId
          ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount cid os0
        RefGraftOneCompValid cap mX S_base localCap B p1.numV maxNodes p1.numComps cid
          cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL p1.inBlk p1.mapV p1.compId
          ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount os_c) ∧
      -- Untouched slots: 0..mX-1, mX+nCN..S_base-1, all unowned entries of cid ≥ m, and blockages of cid ≥ m:
      (∀ u < localCap,
        (∀ cid < m, ∀ k < cn.compCount.getD cid 0, u ≠ mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k) →
        os.2.1.2.1.getD u localCap = localCap ∧ os.2.1.2.2.1.getD u localCap = localCap ∧
        os.2.1.2.2.2.1.getD u 0 = 0 ∧ flatRow os.2.1.2.2.2.2.1 B u = List.replicate B 0) ∧
      (∀ e < maxNodes,
        (∀ cid < m, ∀ k < cn.compCount.getD cid 0, e ≠ refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k) →
        os.2.1.2.2.2.2.2.1.getD e 0 = 0 ∧ flatRow os.2.1.2.2.2.2.2.2 B e = List.replicate B 0) ∧
      (∀ u < localCap,
        (∀ cid (hcid : cid < m), ∀ C, (p1.eUnit ⟨cid, by wr_omega⟩).1 = RefGraftUnit.unblocked C →
          (∀ k < cn.compCount.getD cid 0,
            let ek := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
            ∀ t : V, cn.cnNode.getD ek 0 = nid t → t ≠ homeBag G VG D Tpref X C → u ≠ mX + ek) ∧
          (∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
            b ∈ assocBlockages G VG D Tpref X C → u ≠ S_base + bIdx)) →
        os.2.1.1.getD u localCap = localCap) ∧
      -- Completed components cid < m:
      (∀ cid (hcid : cid < m),
        os.2.2.2.getD cid 0 = refGraftUnitHeight G VG D Tpref X (p1.eUnit ⟨cid, by wr_omega⟩).1 ∧
        (∀ C, (p1.eUnit ⟨cid, by wr_omega⟩).1 = RefGraftUnit.unblocked C →
          let eHome := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) (cn.compCount.getD cid 0 - 1)
          os.2.2.1.getD cid 0 = mX + eHome ∧
          (∀ k < cn.compCount.getD cid 0,
            let ek := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
            ∀ t : V, cn.cnNode.getD ek 0 = nid t →
              os.2.1.2.2.2.1.getD (mX + ek) 0 = (compBag G VG D Tpref X C t).card ∧
              flatRow os.2.1.2.2.2.2.1 B (mX + ek) = encodeBagRow B (compBag G VG D Tpref X C t) ∧
              (os.2.1.2.1.getD (mX + ek) localCap < localCap → os.2.1.2.2.1.getD (mX + ek) localCap < localCap →
                os.2.1.2.1.getD (mX + ek) localCap ≠ os.2.1.2.2.1.getD (mX + ek) localCap) ∧
              (∀ chU < localCap,
                (chU = os.2.1.2.1.getD (mX + ek) localCap ∨ chU = os.2.1.2.2.1.getD (mX + ek) localCap) ↔
                (∃ k' < cn.compCount.getD cid 0, ∃ ch : V,
                  chU = mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k' ∧
                  cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k') 0 = nid ch ∧
                  AT.tree.parent ch = some t) ∨
                (∃ bIdx < nBlk, ∃ b : V,
                  chU = S_base + bIdx ∧ blkL.getD bIdx 0 = nid b ∧
                  b ∈ assocBlockages G VG D Tpref X C ∧ AT.tree.parent b = some t)) ∧
              (∀ k' < cn.compCount.getD cid 0, ∀ ch : V,
                cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k') 0 = nid ch →
                AT.tree.parent ch = some t →
                os.2.1.1.getD (mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k') localCap = mX + ek) ∧
              (∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
                b ∈ assocBlockages G VG D Tpref X C → AT.tree.parent b = some t →
                os.2.1.1.getD (S_base + bIdx) localCap = mX + ek))) ∧
        (∀ b : V, (p1.eUnit ⟨cid, by wr_omega⟩).1 = RefGraftUnit.blocked b →
          ∀ bIdx < nBlk, blkL.getD bIdx 0 = nid b → os.2.2.1.getD cid 0 = S_base + bIdx)) := by
    intro m; induction m with
    | zero =>
      intro _
      dsimp only [refGraftBuildCompTreesModel, os0, st0]
      refine ⟨rfl, List.length_replicate, List.length_replicate, List.length_replicate,
        List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate,
        hur0, huw0, fun _ h => by wr_omega,
        fun u hu _ => ⟨by rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate],
          by rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate],
          by rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate],
          hflatRow_rep0 localCap u hu⟩,
        fun e he _ => ⟨by rw [List.getD_eq_getElem _ _ (by simp; exact he), List.getElem_replicate],
          hflatRow_rep0 maxNodes e he⟩,
        fun u hu _ => by rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate],
        fun _ h => by wr_omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hinF_eq, h1, h2, h3, h4, h5, h6, h7, huR, huW, hval_prev, hunt_u, hunt_e, hunt_p, hdone⟩ :=
        ih (by wr_omega)
      dsimp only [refGraftBuildCompTreesModel]
      wr_set os := refGraftBuildCompTreesModel cap mX S_base localCap B p1.numV
        cn.cnNode cn.cnNext leftL rightL blL bagFlat heightL inXL p1.inBlk p1.mapV p1.compId
        ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount m os0
      dsimp only [refGraftBuildOneCompModel]
      have hisU_m := hisU_get m (by wr_omega)
      have hblkOf_m := hblkOf_get m (by wr_omega)
      -- Split on whether m is unblocked or blocked
      rcases p1.hisUnb_bool m (by wr_omega) with hm1 | hm0
      · -- Unblocked component C
        obtain ⟨C, hC⟩ := (p1.hisUnb_iff m (by wr_omega)).mp hm1
        have hbeq : (isUnbT.getD m 0 == 1) = true := by rw [hisU_m, hm1]; rfl
        simp only [hbeq, ↓reduceIte]
        dsimp only [refGraftBuildUnbCompModel]
        -- Show os.2.1 is fresh for m's entries and assocBlockages C
        have hdisj_owner : ∀ cid < m, ∀ k < cn.compCount.getD cid 0, ∀ k' < cn.compCount.getD m 0,
            refGraftChainAt cn.cnNext (cn.compHead.getD m 0) k' ≠
              refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k := fun cid hcid k hk k' hk' hEq => by
          have h1' := cn.hchain_owner m (by wr_omega) k' hk'
          have h2' := cn.hchain_owner cid (by wr_omega) k hk
          rw [hEq] at h1'; wr_omega
        have hblk_disj : ∀ cid (hcid : cid < m), ∀ C',
            (p1.eUnit ⟨cid, by wr_omega⟩).1 = RefGraftUnit.unblocked C' →
            ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
              b ∈ assocBlockages G VG D Tpref X C → b ∉ assocBlockages G VG D Tpref X C' := by
          intro cid hcid C' hC' bIdx hbIdx b hbeq' hbC hbC'
          have h1' := (p1.hunb_blk_iff m (by wr_omega) C hC bIdx hbIdx b hbeq').mp hbC
          have h2' := (p1.hunb_blk_iff cid (by wr_omega) C' hC' bIdx hbIdx b hbeq').mp hbC'
          wr_omega
        have hfresh_e : ∀ k < cn.compCount.getD m 0,
            let e := refGraftChainAt cn.cnNext (cn.compHead.getD m 0) k
            os.2.1.1.getD (mX + e) localCap = localCap ∧ os.2.1.2.1.getD (mX + e) localCap = localCap ∧
            os.2.1.2.2.1.getD (mX + e) localCap = localCap ∧ os.2.1.2.2.2.1.getD (mX + e) 0 = 0 ∧
            flatRow os.2.1.2.2.2.2.1 B (mX + e) = List.replicate B 0 ∧
            os.2.1.2.2.2.2.2.1.getD e 0 = 0 ∧ flatRow os.2.1.2.2.2.2.2.2 B e = List.replicate B 0 := by
          intro k hk
          wr_set ek := refGraftChainAt cn.cnNext (cn.compHead.getD m 0) k
          have hek_lt := cn.hchain_lt m (by wr_omega) k hk
          have hek_max : ek < maxNodes := lt_of_lt_of_le hek_lt (le_trans cn.hnCN_le hmax)
          have hek_u : mX + ek < localCap := by wr_omega
          have hu := hunt_u (mX + ek) hek_u (fun cid hcid k' hk' h => hdisj_owner cid hcid k' hk' k hk (by wr_omega))
          have he := hunt_e ek hek_max (fun cid hcid k' hk' => hdisj_owner cid hcid k' hk' k hk)
          have hp := hunt_p (mX + ek) hek_u (fun cid hcid C' hC' =>
            ⟨fun k' hk' _ _ _ h => hdisj_owner cid hcid k' hk' k hk (by wr_omega),
             fun bIdx _ _ _ _ h => by wr_omega⟩)
          exact ⟨hp, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, he.1, he.2⟩
        have hfresh_b : ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
            b ∈ assocBlockages G VG D Tpref X C → os.2.1.1.getD (S_base + bIdx) localCap = localCap := by
          intro bIdx hbIdx b hbeq' hbA
          refine hunt_p (S_base + bIdx) (by wr_omega) (fun cid hcid C' hC' => ⟨?_, ?_⟩)
          · intro k' hk' _ _ _ h; have := cn.hchain_lt cid (by wr_omega) k' hk'; wr_omega
          · intro bIdx' hbIdx' b' hb'eq hbA' h
            have : bIdx = bIdx' := by wr_omega
            subst this
            have : b = b' := hinj (hbeq'.symm.trans hb'eq)
            subst this
            exact hblk_disj cid hcid C' hC' bIdx hbIdx b hbeq' hbA hbA'
        have hone := refGraft_buildUnbOne_spec hAT hpref hne hmin hinj hlt hVGn
          hleft hright hdisj hch hbl hbag hinF_len hinF hinX_len hinX p1 hif_spec cn
          hmax hS_base hlocalCap m (by wr_omega) C hC os.2.1 h1 h2 h3 h4 h5 h6 h7 hfresh_e hfresh_b
          (cn.compCount.getD m 0) le_rfl
        have hpos_m := cn.hunb_pos m (by wr_omega) C hC
        have hres1_eq := hone.2.2.2.2.2.2.2.2.1 hpos_m
        have hhome_eq := cn.hunb_last_home m (by wr_omega) C hC
        have hres1_lt := cn.hchain_lt m (by wr_omega) (cn.compCount.getD m 0 - 1) (by wr_omega)
        -- inF restoration:
        have hinF_rest : refGraftUnmarkCNModel cn.cnNode cn.cnNext (cn.compHead.getD m 0) (cn.compCount.getD m 0)
            (refGraftMarkCNModel cn.cnNode cn.cnNext mX (cn.compHead.getD m 0) (cn.compCount.getD m 0) os.1) = inFL := by
          rw [hinF_eq]
          exact refGraftUnmarkCNModel_after_mark _ _ _ _ _ _
            (fun j hj => by obtain ⟨t, _, ht⟩ := hcnNode_inF _ (cn.hchain_lt m (by wr_omega) j hj); rw [ht, hinF_len]; exact hlt t)
            (fun j hj => by obtain ⟨t, htF, ht⟩ := hcnNode_inF _ (cn.hchain_lt m (by wr_omega) j hj); rw [ht, hinF t, ite_eq_left_iff.mpr fun h => absurd htF h])
        -- Validity at m:
        have hval_m : RefGraftOneCompValid cap mX S_base localCap B p1.numV maxNodes p1.numComps m
            cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL p1.inBlk p1.mapV p1.compId
            ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount os := by
          rw [RefGraftOneCompValid_def]
          refine ⟨by wr_omega, by rw [hinF_eq, hinF_len], huR, huW, fun _ => ?_, fun h => absurd (hisU_m.trans hm1) h⟩
          rw [RefGraftUnbCompValid_def]
          rw [hinF_eq]
          refine ⟨by wr_omega, hinF_len, huR, huW, hpos_m, fun j hj => ?_, hone.1,
            by rw [hres1_eq]; exact lt_of_lt_of_le hres1_lt (le_trans cn.hnCN_le hmax),
            by rw [hres1_eq, hhome_eq]; exact hlt _,
            by rw [hres1_eq]; wr_omega⟩
          have hej := cn.hchain_lt m (by wr_omega) j hj
          obtain ⟨t, _, ht⟩ := hcnNode_inF _ hej
          exact ⟨lt_of_lt_of_le hej (le_trans cn.hnCN_le hmax), by rw [ht]; exact hlt t⟩
        -- Extract res := buildOneTree
        wr_set inF1 := refGraftMarkCNModel cn.cnNode cn.cnNext mX (cn.compHead.getD m 0) (cn.compCount.getD m 0) inFL
        wr_set res := refGraftBuildOneTreeModel cap mX S_base localCap B p1.numV (cn.compHead.getD m 0) m
          cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL inF1 p1.inBlk p1.mapV p1.compId
          ifaceLen ifaceFlat (cn.compCount.getD m 0) 0 os.2.1
        rw [hinF_rest]
        -- Note `os.1 = inFL`, so `res` in the goal equals our `set res`
        have hos1_eq : refGraftMarkCNModel cn.cnNode cn.cnNext mX (cn.compHead.getD m 0) (cn.compCount.getD m 0) os.1 = inF1 := by
          rw [hinF_eq]
        rw [hos1_eq]
        refine ⟨rfl, hone.2.1, hone.2.2.1, hone.2.2.2.1, hone.2.2.2.2.1, hone.2.2.2.2.2.1,
          hone.2.2.2.2.2.2.1, hone.2.2.2.2.2.2.2.1, by rw [List.length_set, huR], by rw [List.length_set, huW],
          ?_, ?_, ?_, ?_, ?_⟩
        · intro cid hcid
          by_cases hcm : cid < m
          · exact hval_prev cid hcm
          · have : cid = m := by wr_omega
            subst this
            exact hval_m
        · intro u hu hno
          have h1' := hone.2.2.2.2.2.2.2.2.2.1 u hu (fun j hj => hno m (by wr_omega) j hj)
          have h2' := hunt_u u hu (fun cid hcid j hj => hno cid (by wr_omega) j hj)
          exact ⟨h1'.1.trans h2'.1, h1'.2.1.trans h2'.2.1, h1'.2.2.1.trans h2'.2.2.1, h1'.2.2.2.trans h2'.2.2.2⟩
        · intro e he hno
          have h1' := hone.2.2.2.2.2.2.2.2.2.2.1 e he (fun j hj => hno m (by wr_omega) j hj)
          have h2' := hunt_e e he (fun cid hcid j hj => hno cid (by wr_omega) j hj)
          exact ⟨h1'.1.trans h2'.1, h1'.2.trans h2'.2⟩
        · intro u hu hno
          have h1' := hone.2.2.2.2.2.2.2.2.2.2.2.1 u hu (fun j hj t ht => by
            have hno_m := hno m (by wr_omega) C hC
            refine ⟨fun k' hk' ch hkeq hpar => hno_m.1 k' hk' ch hkeq ?_,
              fun bIdx hbIdx b hbeq hbA _ => hno_m.2 bIdx hbIdx b hbeq hbA⟩
            intro hch_home
            have hcolC := (hC_props m (by wr_omega) C hC).1
            have ht_cn : t ∈ compNodes G VG D Tpref X C := by
              simp only [compNodes, (hC_props m (by wr_omega) C hC).2, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
              exact Or.inl ((cn.hunb_chain_iff m (by wr_omega) C hC t).mp ⟨j, hj, ht⟩)
            have hanc := (compNodes_subtree_props hAT.1 hpref hne hmin hcolC).2.1 t ht_cn
            rw [← hch_home] at hanc
            have hdepth := D.tree.depth_eq_succ_of_parent hpar
            have hle := D.tree.depth_le_of_ancestor hanc
            wr_omega)
          exact h1'.trans (hunt_p u hu (fun cid hcid C' hC' => hno cid (by wr_omega) C' hC'))
        · intro cid hcid
          by_cases hcm : cid < m
          · have hne_cm : cid ≠ m := by wr_omega
            have huR_ne : (os.2.2.1.set m (mX + res.1)).getD cid 0 = os.2.2.1.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huR]; wr_omega),
                List.getElem_set_ne (Ne.symm hne_cm), ← List.getD_eq_getElem _ _ (by rw [huR]; wr_omega)]
            have huW_ne : (os.2.2.2.set m (heightL.getD (cn.cnNode.getD res.1 0) 0)).getD cid 0 = os.2.2.2.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huW]; wr_omega),
                List.getElem_set_ne (Ne.symm hne_cm), ← List.getD_eq_getElem _ _ (by rw [huW]; wr_omega)]
            obtain ⟨hd_w, hd_u, hd_b⟩ := hdone cid hcm
            refine ⟨huW_ne.trans hd_w, fun C' hC' => ?_, fun b hb bIdx hbIdx hbeq => huR_ne.trans (hd_b b hb bIdx hbIdx hbeq)⟩
            obtain ⟨hroot', hnodes'⟩ := hd_u C' hC'
            refine ⟨huR_ne.trans hroot', fun k hk t ht => ?_⟩
            wr_set ek := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
            have hek_lt := cn.hchain_lt cid (by wr_omega) k hk
            have hek_u : mX + ek < localCap := by wr_omega
            have hpres_u := hone.2.2.2.2.2.2.2.2.2.1 (mX + ek) hek_u
              (fun j hj h => hdisj_owner cid hcm k hk j hj (by wr_omega))
            have hnd := hnodes' k hk t ht
            refine ⟨hpres_u.2.2.1.trans hnd.1, hpres_u.2.2.2.trans hnd.2.1,
              by rw [hpres_u.1, hpres_u.2.1]; exact hnd.2.2.1,
              fun chU hchU => by rw [hpres_u.1, hpres_u.2.1]; exact hnd.2.2.2.1 chU hchU, ?_, ?_⟩
            · intro k' hk' ch hkeq hpar
              have hk'_u : mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k' < localCap := by
                have := cn.hchain_lt cid (by wr_omega) k' hk'; wr_omega
              have hpres_p := hone.2.2.2.2.2.2.2.2.2.2.2.1 _ hk'_u (fun j hj _ _ =>
                ⟨fun k'' hk'' _ _ _ h => hdisj_owner cid hcm k' hk' k'' hk'' (by wr_omega),
                 fun bIdx _ _ _ _ h => by have := cn.hchain_lt cid (by wr_omega) k' hk'; wr_omega⟩)
              exact hpres_p.trans (hnd.2.2.2.2.1 k' hk' ch hkeq hpar)
            · intro bIdx hbIdx b hbeq hbA hpar
              have hpres_p := hone.2.2.2.2.2.2.2.2.2.2.2.1 (S_base + bIdx) (by wr_omega) (fun j hj _ _ =>
                ⟨fun k'' hk'' _ _ _ h => by have := cn.hchain_lt m (by wr_omega) k'' hk''; wr_omega,
                 fun bIdx' hbIdx' b' hb'eq hbA' _ h => by
                   have : bIdx = bIdx' := by wr_omega
                   subst this
                   have : b = b' := hinj (hbeq.symm.trans hb'eq)
                   subst this
                   exact hblk_disj cid hcm C' hC' bIdx hbIdx b hbeq hbA' hbA⟩)
              exact hpres_p.trans (hnd.2.2.2.2.2 bIdx hbIdx b hbeq hbA hpar)
          · have hcm_eq : cid = m := by wr_omega
            subst cid
            have huR_self : (os.2.2.1.set m (mX + res.1)).getD m 0 = mX + res.1 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huR]; wr_omega), List.getElem_set_self]
            have huW_self : (os.2.2.2.set m (heightL.getD (cn.cnNode.getD res.1 0) 0)).getD m 0 =
                heightL.getD (cn.cnNode.getD res.1 0) 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huW]; wr_omega), List.getElem_set_self]
            refine ⟨?_, fun C' hC' => ?_, fun b hb => by rw [hC] at hb; cases hb⟩
            · rw [huW_self, hres1_eq, hhome_eq, hheight, hC]; rfl
            · have hCeq : C' = C := RefGraftUnit.unblocked.inj (hC'.symm.trans hC)
              subst hCeq
              refine ⟨huR_self.trans (by rw [hres1_eq]), fun k hk t ht => ?_⟩
              have hpr := hone.2.2.2.2.2.2.2.2.2.2.2.2 k hk t ht
              exact ⟨hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1, hpr.2.2.2.2.2.2.1,
                hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2⟩
      · -- Blocked component b
        obtain ⟨b, hb, hbIdx_lt, hbeq, _⟩ := (p1.hisUnb_zero_iff m (by wr_omega)).mp hm0
        have hbeq_f : (isUnbT.getD m 0 == 1) = false := by rw [hisU_m, hm0]; rfl
        simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
        have hcnt0 := cn.hblk_zero m (by wr_omega) b hb
        have hval_m : RefGraftOneCompValid cap mX S_base localCap B p1.numV maxNodes p1.numComps m
            cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL p1.inBlk p1.mapV p1.compId
            ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount os := by
          rw [RefGraftOneCompValid_def]
          refine ⟨by wr_omega, by rw [hinF_eq, hinF_len], huR, huW, fun h => by rw [hisU_m, hm0] at h; wr_omega, fun _ => ?_⟩
          dsimp only; rw [hblkOf_m, hbeq]; exact ⟨by wr_omega, hlt b, by wr_omega⟩
        refine ⟨hinF_eq, h1, h2, h3, h4, h5, h6, h7, by rw [List.length_set, huR], by rw [List.length_set, huW],
          ?_, ?_, ?_, ?_, ?_⟩
        · intro cid hcid
          by_cases hcm : cid < m
          · exact hval_prev cid hcm
          · have : cid = m := by wr_omega
            subst this
            exact hval_m
        · intro u hu hno
          exact hunt_u u hu (fun cid hcid k hk => hno cid (by wr_omega) k hk)
        · intro e he hno
          exact hunt_e e he (fun cid hcid k hk => hno cid (by wr_omega) k hk)
        · intro u hu hno
          exact hunt_p u hu (fun cid hcid C' hC' => hno cid (by wr_omega) C' hC')
        · intro cid hcid
          by_cases hcm : cid < m
          · have hne_cm : cid ≠ m := by wr_omega
            have huR_ne : (os.2.2.1.set m (S_base + blkOfT.getD m 0)).getD cid 0 = os.2.2.1.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huR]; wr_omega),
                List.getElem_set_ne (Ne.symm hne_cm), ← List.getD_eq_getElem _ _ (by rw [huR]; wr_omega)]
            have huW_ne : (os.2.2.2.set m (heightL.getD (blkL.getD (blkOfT.getD m 0) 0) 0)).getD cid 0 = os.2.2.2.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huW]; wr_omega),
                List.getElem_set_ne (Ne.symm hne_cm), ← List.getD_eq_getElem _ _ (by rw [huW]; wr_omega)]
            obtain ⟨hd_w, hd_u, hd_b⟩ := hdone cid hcm
            exact ⟨huW_ne.trans hd_w,
              fun C' hC' => ⟨huR_ne.trans (hd_u C' hC').1, (hd_u C' hC').2⟩,
              fun b' hb' bIdx hbIdx hb'eq => huR_ne.trans (hd_b b' hb' bIdx hbIdx hb'eq)⟩
          · have hcm_eq : cid = m := by wr_omega
            subst cid
            have huR_self : (os.2.2.1.set m (S_base + blkOfT.getD m 0)).getD m 0 = S_base + p1.blkOfCid.getD m 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huR]; wr_omega), List.getElem_set_self, hblkOf_m]
            have huW_self : (os.2.2.2.set m (heightL.getD (blkL.getD (blkOfT.getD m 0) 0) 0)).getD m 0 =
                AT.tree.height b := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, huW]; wr_omega), List.getElem_set_self,
                hblkOf_m, hbeq, hheight]
            refine ⟨(by rw [huW_self, hb]; rfl), (fun C' hC' => by rw [hb] at hC'; cases hC'), fun b' hb' bIdx hbIdx hb'eq => ?_⟩
            have hb_eq : b' = b := RefGraftUnit.blocked.inj (hb'.symm.trans hb)
            subst b'
            rw [huR_self, (p1.hblk_comp_iff m (by wr_omega) b hb bIdx hbIdx hb'eq).2]
  -- Extract final state at m = p1.numComps
  wr_set rFin := refGraftBuildCompTreesModel cap mX S_base localCap B p1.numV
    cn.cnNode cn.cnNext leftL rightL blL bagFlat heightL inXL p1.inBlk p1.mapV p1.compId
    ifaceLen ifaceFlat isUnbT blkOfT blkL cn.compHead cn.compCount p1.numComps os0
  obtain ⟨hfin_inF, hfin_1, hfin_2, hfin_3, hfin_4, hfin_5, _, _, hfin_uR, hfin_uW,
    hfin_val, hfin_unt_u, _, hfin_unt_p, hfin_done⟩ := hOuter p1.numComps le_rfl
  refine ⟨{
    locPar := rFin.2.1.1
    locLeft := rFin.2.1.2.1
    locRight := rFin.2.1.2.2.1
    locBL := rFin.2.1.2.2.2.1
    locBag := rFin.2.1.2.2.2.2.1
    unitRoot := rFin.2.2.1
    unitWeight := rFin.2.2.2
    hpar_len := hfin_1
    hleft_len := hfin_2
    hright_len := hfin_3
    hbl_len := hfin_4
    hbag_len := hfin_5
    hroot_len := hfin_uR
    hweight_len := hfin_uW
    hweight_eq := fun cid hcid => (hfin_done cid hcid).1
    hroot_unb := fun cid hcid C hC => by
      have hpos := cn.hunb_pos cid hcid C hC
      wr_set eHome := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) (cn.compCount.getD cid 0 - 1)
      have heH_lt := cn.hchain_lt cid hcid (cn.compCount.getD cid 0 - 1) (by wr_omega)
      have hpar_home : rFin.2.1.1.getD (mX + eHome) localCap = localCap := by
        refine hfin_unt_p (mX + eHome) (by wr_omega) (fun cid' hcid' C' hC' => ⟨?_, ?_⟩)
        · intro k' hk' ek' t ht ht_ne hEq
          have heq_e : refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) (cn.compCount.getD cid 0 - 1) =
              refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k' := Nat.add_left_cancel hEq
          have hc_eq : cid = cid' := by
            have h1' := cn.hchain_owner cid hcid (cn.compCount.getD cid 0 - 1) (by wr_omega)
            have h2' := cn.hchain_owner cid' hcid' k' hk'
            rw [heq_e] at h1'; exact h1'.symm.trans h2'
          subst hc_eq
          have hCeq : C = C' := RefGraftUnit.unblocked.inj (hC.symm.trans hC')
          subst hCeq
          have ht_home : t = homeBag G VG D Tpref X C := by
            have hht : cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k') 0 = nid t := ht
            rw [← heq_e, cn.hunb_last_home cid hcid C hC] at hht
            exact hinj hht.symm
          exact ht_ne ht_home
        · intro bIdx _ _ _ _ h; wr_omega
      exact ⟨((hfin_done cid hcid).2.1 C hC).1, cn.hunb_last_home cid hcid C hC, hpar_home⟩
    hroot_blk := fun cid hcid b hb bIdx hbIdx hbeq => by
      have hpar_b : rFin.2.1.1.getD (S_base + bIdx) localCap = localCap := by
        refine hfin_unt_p (S_base + bIdx) (by wr_omega) (fun cid' hcid' C' hC' => ⟨?_, ?_⟩)
        · intro k' hk' _ _ _ h; have := cn.hchain_lt cid' hcid' k' hk'; wr_omega
        · intro bIdx' hbIdx' b' hb'eq hbA' h
          have : bIdx = bIdx' := by wr_omega
          subst this
          have : b = b' := hinj (hbeq.symm.trans hb'eq)
          subst this
          have h1' := (p1.hunb_blk_iff cid' hcid' C' hC' bIdx hbIdx b hbeq).mp hbA'
          have h2' := (p1.hblk_comp_iff cid hcid b hb bIdx hbIdx hbeq).1
          have hcid_eq : cid = cid' := h2'.symm.trans h1'
          subst hcid_eq; rw [hb] at hC'; cases hC'
      exact ⟨(hfin_done cid hcid).2.2 b hb bIdx hbIdx hbeq, hpar_b⟩
    hnode_bag := fun cid hcid C hC k hk t ht =>
      let h := ((hfin_done cid hcid).2.1 C hC).2 k hk t ht
      ⟨h.1, h.2.1⟩
    hnode_children := fun cid hcid C hC k hk t ht =>
      let h := ((hfin_done cid hcid).2.1 C hC).2 k hk t ht
      ⟨h.2.2.1, h.2.2.2.1⟩
    hnode_par := fun cid hcid C hC k hk t ht => by
      wr_set ek := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
      have hek_lt := cn.hchain_lt cid hcid k hk
      constructor
      · intro ht_home
        refine hfin_unt_p (mX + ek) (by wr_omega) (fun cid' hcid' C' hC' => ⟨?_, ?_⟩)
        · intro k' hk' ek' t' ht' ht'_ne hEq
          have heq_e : refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k =
              refGraftChainAt cn.cnNext (cn.compHead.getD cid' 0) k' := Nat.add_left_cancel hEq
          have hc_eq : cid = cid' := by
            have h1' := cn.hchain_owner cid hcid k hk
            have h2' := cn.hchain_owner cid' hcid' k' hk'
            rw [heq_e] at h1'; exact h1'.symm.trans h2'
          subst hc_eq
          have hCeq : C = C' := RefGraftUnit.unblocked.inj (hC.symm.trans hC')
          subst hCeq
          have : t' = t := by
            have hht' : cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k') 0 = nid t' := ht'
            rw [← heq_e] at hht'
            exact hinj (hht'.symm.trans ht)
          exact ht'_ne (this.trans ht_home)
        · intro bIdx _ _ _ _ h; wr_omega
      · intro p hp ht_ne
        have ⟨hcolC, hunbC⟩ := hC_props cid hcid C hC
        have ht_in := (cn.hunb_chain_iff cid hcid C hC t).mp ⟨k, hk, ht⟩
        have ht_cn : t ∈ compNodes G VG D Tpref X C := by
          simp only [compNodes, hunbC, ↓reduceIte, Finset.mem_union, Finset.mem_filter]; exact Or.inl ht_in
        have hp_cn := (compNodes_subtree_props hAT.1 hpref hne hmin hcolC).2.2.1 t ht_cn ht_ne p hp
        have hpF : p ∈ F := AT.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X)
          ht_in.1 (AT.tree.ancestor_of_parent hp)
        have hpC : (C ∩ AT.bag p).Nonempty := by
          change p ∈ compNodes G VG D Tpref X C at hp_cn
          simp only [compNodes, hunbC, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hp_cn
          rcases hp_cn with ⟨_, h⟩ | ⟨b, hbA, hpSub⟩
          · exact h
          · exfalso
            have hbB : b ∈ blockages G VG D Tpref X := by
              simp only [assocBlockages, hunbC, ↓reduceIte, Finset.mem_filter] at hbA; exact hbA.1
            have hb_notF : b ∉ F := (D.tree.mem_appendices_iff.mp
              ((appendices_exploration_eq_blockages G VG hpref hne X).symm ▸ hbB)).1
            exact hb_notF (AT.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X)
              hpF ((D.tree.mem_subtree_iff).mp hpSub))
        obtain ⟨kp, hkp, hkp_eq⟩ := (cn.hunb_chain_iff cid hcid C hC p).mpr ⟨hpF, hpC⟩
        exact ⟨kp, hkp, hkp_eq, (((hfin_done cid hcid).2.1 C hC).2 kp hkp p hkp_eq).2.2.2.2.1 k hk t ht hp⟩
    hblk_par := fun bIdx hbIdx b hbeq => by
      obtain ⟨b', hb'B, hb'_eq⟩ := hblk_mem bIdx hbIdx
      have : b = b' := hinj (hbeq.symm.trans hb'_eq); subst this
      wr_set cid := p1.compId.getD (p1.numV + bIdx) N_H
      have hcid : cid < p1.numComps := p1.hcompId_lt (p1.numV + bIdx) (by wr_omega)
      cases hu_case : (p1.eUnit ⟨cid, hcid⟩).1 with
      | unblocked C =>
        left
        have hbA : b ∈ assocBlockages G VG D Tpref X C :=
          (p1.hunb_blk_iff cid hcid C hu_case bIdx hbIdx b hbeq).mpr rfl
        have ⟨hcolC, hunbC⟩ := hC_props cid hcid C hu_case
        have hbApp : b ∈ D.tree.appendices F := by
          rwa [appendices_exploration_eq_blockages G VG hpref hne X]
        obtain ⟨hb_notF, p, hpF, hpb⟩ := (D.tree.mem_appendices_iff).mp hbApp
        -- Show p ∈ compNodes_F(C): since b ∈ assocBlockages C, C ∩ D.bag b is nonempty,
        -- and since C is unblocked, ∃ u ∈ C ∩ D.adhesion b ⊆ C ∩ D.bag p!
        have hpC : (C ∩ AT.bag p).Nonempty := by
          have hb_cn : b ∈ compNodes G VG D Tpref X C := by
            simp only [compNodes, hunbC, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
            exact Or.inr ⟨b, hbA, D.tree.self_mem_subtree b⟩
          have hb_ne_home : b ≠ homeBag G VG D Tpref X C := fun h => by
            have hhb := homeBag_spec hAT.1 hpref hne hmin hcolC
            have hrF := (Finset.mem_sdiff.mp (lemma_4_21 hAT.1 hpref hne hmin hcolC hunbC hhb).1).1
            exact hb_notF (h ▸ hrF)
          have hp_cn := (compNodes_subtree_props hAT.1 hpref hne hmin hcolC).2.2.1 b hb_cn hb_ne_home p hpb
          change p ∈ compNodes G VG D Tpref X C at hp_cn
          simp only [compNodes, hunbC, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hp_cn
          rcases hp_cn with ⟨_, h⟩ | ⟨b2, hb2A, hpSub⟩
          · exact h
          · exfalso
            have hb2B : b2 ∈ blockages G VG D Tpref X := by
              simp only [assocBlockages, hunbC, ↓reduceIte, Finset.mem_filter] at hb2A; exact hb2A.1
            have hb2_notF : b2 ∉ F := (D.tree.mem_appendices_iff.mp
              ((appendices_exploration_eq_blockages G VG hpref hne X).symm ▸ hb2B)).1
            exact hb2_notF (AT.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X)
              hpF ((D.tree.mem_subtree_iff).mp hpSub))
        obtain ⟨kp, hkp, hkp_eq⟩ := (cn.hunb_chain_iff cid hcid C hu_case p).mpr ⟨hpF, hpC⟩
        exact ⟨cid, hcid, C, hu_case, hbA, kp, hkp, p, hpb, hkp_eq,
          (((hfin_done cid hcid).2.1 C hu_case).2 kp hkp p hkp_eq).2.2.2.2.2 bIdx hbIdx b hbeq hbA hpb⟩
      | blocked b2 =>
        right
        have hb_eq2 : b = b2 := hinj (hbeq.symm.trans ((p1.hblk_only_self cid hcid b2 hu_case).2 bIdx hbIdx |>.mp rfl))
        subst hb_eq2
        have hpar_b : rFin.2.1.1.getD (S_base + bIdx) localCap = localCap := by
          refine hfin_unt_p (S_base + bIdx) (by wr_omega) (fun cid' hcid' C' hC' => ⟨?_, ?_⟩)
          · intro k' hk' _ _ _ h; have := cn.hchain_lt cid' hcid' k' hk'; wr_omega
          · intro bIdx' hbIdx' b' hb'eq hbA' h
            have : bIdx = bIdx' := by wr_omega
            subst this
            have : b = b' := hinj (hbeq.symm.trans hb'eq)
            subst this
            have h1' := (p1.hunb_blk_iff cid' hcid' C' hC' bIdx hbIdx b hbeq).mp hbA'
            have hcid_eq : cid = cid' := h1'
            subst hcid_eq; rw [hu_case] at hC'; cases hC'
        exact ⟨cid, hcid, hu_case, hpar_b⟩
    hdx_untouched := fun u hu => by
      have hu_lt : u < localCap := by wr_omega
      have h1' := hfin_unt_u u hu_lt (fun cid hcid k hk => by wr_omega)
      have h2' := hfin_unt_p u hu_lt (fun cid hcid C' _ =>
        ⟨fun k hk _ _ _ => by wr_omega, fun bIdx _ _ _ _ => by wr_omega⟩)
      exact ⟨h2', h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2⟩
    hint_untouched := fun u hu1 hu2 => by
      have hu_lt : u < localCap := by wr_omega
      have h1' := hfin_unt_u u hu_lt (fun cid hcid k hk => by have := cn.hchain_lt cid hcid k hk; wr_omega)
      have h2' := hfin_unt_p u hu_lt (fun cid hcid C' _ =>
        ⟨fun k hk _ _ _ => by have := cn.hchain_lt cid hcid k hk; wr_omega,
         fun bIdx _ _ _ _ => by wr_omega⟩)
      exact ⟨h2', h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2⟩
    hblk_children_none := fun bIdx hbIdx => by
      have h1' := hfin_unt_u (S_base + bIdx) (by wr_omega)
        (fun cid hcid k hk => by have := cn.hchain_lt cid hcid k hk; wr_omega)
      exact ⟨h1'.1, h1'.2.1⟩
  }, hfin_inF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun cid hcid => ⟨hfin_val cid hcid, by
    have hle : cn.compCount.getD cid 0 ≤ ∑ c ∈ Finset.range p1.numComps, cn.compCount.getD c 0 :=
      Finset.single_le_sum (f := fun c => cn.compCount.getD c 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcid)
    rw [cn.hsum_cnt] at hle; exact le_trans hle (le_trans cn.hnCN_le hmax)⟩⟩

end RefGraftBuildCompTreesBridge

end MinorDecomp.Dyn
