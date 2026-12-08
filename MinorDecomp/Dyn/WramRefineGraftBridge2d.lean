module

public import MinorDecomp.Dyn.WramRefineGraftBridge2c

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b-2 Single-Component Tree Builder Bridge (`WramRefineGraftBridge2d`)

Proves `refGraft_buildUnbOne_spec`, the semantic specification of `refGraftBuildOneTreeModel`
for a single unblocked component `cid`, establishing exact `xBag`, `locBag`, child/parent links,
and `RefGraftOneNodeValid` invariants along the component's bottom-up node chain.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section RefGraftBuildCompTreesBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Semantic specification of `refGraftBuildOneTreeModel` for a single unblocked component `cid`,
used by `refGraft_buildCompTrees_spec`. -/
lemma refGraft_buildUnbOne_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes mX S_base localCap : ℕ} {nid : V → ℕ}
    {leftL rightL blL bagFlat inFL inXL blkL ifaceLen ifaceFlat : List ℕ}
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
    (hinF_len : inFL.length = cap)
    (hinF : ∀ x : V, inFL.getD (nid x) 0 = if x ∈ exploration G VG AT.toRootedTD Tpref X then 1 else 0)
    (hinX_len : inXL.length = n)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (hif_spec : ∀ cid (hcid : cid < p1.numComps),
      let I := refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1
      ifaceLen.getD cid 0 = I.card ∧ I.card ≤ B ∧
      (flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0) = I.sort (· ≤ ·))
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (hmax : nTot * B ≤ maxNodes)
    (hS_base : mX + cn.nCN ≤ S_base) (hlocalCap : S_base + nBlk ≤ localCap) :
    let D := AT.toRootedTD
    ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ (st : RefGraftLocState),
    st.1.length = localCap → st.2.1.length = localCap → st.2.2.1.length = localCap →
    st.2.2.2.1.length = localCap → st.2.2.2.2.1.length = localCap * B →
    st.2.2.2.2.2.1.length = maxNodes → st.2.2.2.2.2.2.length = maxNodes * B →
    -- Every entry e owned by cid is fresh in st:
    (∀ k < cn.compCount.getD cid 0,
      let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
      st.1.getD (mX + e) localCap = localCap ∧ st.2.1.getD (mX + e) localCap = localCap ∧
      st.2.2.1.getD (mX + e) localCap = localCap ∧ st.2.2.2.1.getD (mX + e) 0 = 0 ∧
      flatRow st.2.2.2.2.1 B (mX + e) = List.replicate B 0 ∧
      st.2.2.2.2.2.1.getD e 0 = 0 ∧ flatRow st.2.2.2.2.2.2 B e = List.replicate B 0) →
    -- Every blockage associated with C has fresh locPar = localCap in st:
    (∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
      b ∈ assocBlockages G VG D Tpref X C → st.1.getD (S_base + bIdx) localCap = localCap) →
    let head := cn.compHead.getD cid 0
    let cnt := cn.compCount.getD cid 0
    let inF1 := refGraftMarkCNModel cn.cnNode cn.cnNext mX head cnt inFL
    ∀ step ≤ cnt,
      let res := refGraftBuildOneTreeModel cap mX S_base localCap B p1.numV head cid
        cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL inF1 p1.inBlk p1.mapV p1.compId
        ifaceLen ifaceFlat step 0 st
      -- Validity for all j < step:
      (∀ j < step,
        let rj := refGraftBuildOneTreeModel cap mX S_base localCap B p1.numV head cid
          cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL inF1 p1.inBlk p1.mapV p1.compId
          ifaceLen ifaceFlat j 0 st
        RefGraftOneNodeValid cap mX S_base localCap B p1.numV maxNodes p1.numComps
          (refGraftChainAt cn.cnNext head j) cid cn.cnNode leftL rightL blL bagFlat inXL inF1
          p1.inBlk p1.mapV p1.compId ifaceLen ifaceFlat rj.2) ∧
      -- Lengths:
      res.2.1.length = localCap ∧ res.2.2.1.length = localCap ∧ res.2.2.2.1.length = localCap ∧
      res.2.2.2.2.1.length = localCap ∧ res.2.2.2.2.2.1.length = localCap * B ∧
      res.2.2.2.2.2.2.1.length = maxNodes ∧ res.2.2.2.2.2.2.2.length = maxNodes * B ∧
      (0 < step → res.1 = refGraftChainAt cn.cnNext head (step - 1)) ∧
      -- Untouched outside cid's processed nodes and their children:
      (∀ u < localCap,
        (∀ j < step, u ≠ mX + refGraftChainAt cn.cnNext head j) →
        res.2.2.1.getD u localCap = st.2.1.getD u localCap ∧
        res.2.2.2.1.getD u localCap = st.2.2.1.getD u localCap ∧
        res.2.2.2.2.1.getD u 0 = st.2.2.2.1.getD u 0 ∧
        flatRow res.2.2.2.2.2.1 B u = flatRow st.2.2.2.2.1 B u) ∧
      (∀ e < maxNodes,
        (∀ j < step, e ≠ refGraftChainAt cn.cnNext head j) →
        res.2.2.2.2.2.2.1.getD e 0 = st.2.2.2.2.2.1.getD e 0 ∧
        flatRow res.2.2.2.2.2.2.2 B e = flatRow st.2.2.2.2.2.2 B e) ∧
      (∀ u < localCap,
        (∀ j < step,
          let ej := refGraftChainAt cn.cnNext head j
          ∀ t : V, cn.cnNode.getD ej 0 = nid t →
            (∀ k' < cnt, ∀ ch : V, cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid ch →
              AT.tree.parent ch = some t → u ≠ mX + refGraftChainAt cn.cnNext head k') ∧
            (∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
              b ∈ assocBlockages G VG D Tpref X C → AT.tree.parent b = some t → u ≠ S_base + bIdx)) →
        res.2.1.getD u localCap = st.1.getD u localCap) ∧
      -- Processed nodes j < step have exact xBag, locBag, children, and children's locPar:
      (∀ j < step,
        let ej := refGraftChainAt cn.cnNext head j
        ∀ t : V, cn.cnNode.getD ej 0 = nid t →
          let XSub := openNeigh G VG C ∩ D.bags (D.tree.subtree t)
          res.2.2.2.2.2.2.1.getD ej 0 = XSub.card ∧ XSub.card ≤ B ∧
          flatRow res.2.2.2.2.2.2.2 B ej = encodeBagRow B XSub ∧
          res.2.2.2.2.1.getD (mX + ej) 0 = (compBag G VG D Tpref X C t).card ∧
          flatRow res.2.2.2.2.2.1 B (mX + ej) = encodeBagRow B (compBag G VG D Tpref X C t) ∧
          (res.2.2.1.getD (mX + ej) localCap < localCap → res.2.2.2.1.getD (mX + ej) localCap < localCap →
            res.2.2.1.getD (mX + ej) localCap ≠ res.2.2.2.1.getD (mX + ej) localCap) ∧
          (∀ chU < localCap,
            (chU = res.2.2.1.getD (mX + ej) localCap ∨ chU = res.2.2.2.1.getD (mX + ej) localCap) ↔
            (∃ k' < cnt, ∃ ch : V,
              chU = mX + refGraftChainAt cn.cnNext head k' ∧
              cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid ch ∧
              AT.tree.parent ch = some t) ∨
            (∃ bIdx < nBlk, ∃ b : V,
              chU = S_base + bIdx ∧ blkL.getD bIdx 0 = nid b ∧
              b ∈ assocBlockages G VG D Tpref X C ∧ AT.tree.parent b = some t)) ∧
          (∀ k' < cnt, ∀ ch : V,
            cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid ch →
            AT.tree.parent ch = some t →
            res.2.1.getD (mX + refGraftChainAt cn.cnNext head k') localCap = mX + ej) ∧
          (∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
            b ∈ assocBlockages G VG D Tpref X C → AT.tree.parent b = some t →
            res.2.1.getD (S_base + bIdx) localCap = mX + ej)) := by
  intro D
  wr_set F := exploration G VG D Tpref X
  wr_set N_H := p1.numV + nBlk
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
  intro cid hcid C hC st hs1 hs2 hs3 hs4 hs5 hs6 hs7 hfresh_e hfresh_b head cnt inF1
  obtain ⟨hcolC, hunbC⟩ := hC_props cid hcid C hC
  have hifC := hif_spec cid hcid
  rw [hC] at hifC
  dsimp only [refGraftUnitIface] at hifC
  have hnode_lt_inF : ∀ j < cnt, cn.cnNode.getD (refGraftChainAt cn.cnNext head j) 0 < inFL.length := by
    intro j hj
    obtain ⟨t, _, ht_eq⟩ := hcnNode_inF _ (cn.hchain_lt cid hcid j hj)
    rw [ht_eq, hinF_len]; exact hlt t
  have hinF1_get := refGraftMarkCNModel_getD (mX := mX) hnode_lt_inF (hcnNode_inj cid hcid) cnt le_rfl
  -- Helper: what inF1[ch] equals for any tree node ch : V
  have hinF1_of_V : ∀ ch : V,
      (∃ k' < cnt, cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid ch ∧
        inF1.getD (nid ch) 0 = mX + refGraftChainAt cn.cnNext head k' + 2) ∨
      ((∀ k' < cnt, cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 ≠ nid ch) ∧
        inF1.getD (nid ch) 0 ≤ 1) := by
    intro ch
    have hget := hinF1_get (nid ch) (by rw [hinF_len]; exact hlt ch)
    by_cases hex : ∃ k' < cnt, cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid ch
    · left
      simp only [hex, ↓reduceDIte] at hget
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, hget⟩
    · right
      simp only [hex, ↓reduceDIte] at hget
      refine ⟨fun k' hk' hEq => hex ⟨k', hk', hEq⟩, ?_⟩
      rw [hget, hinF ch]; split_ifs <;> wr_omega
  -- Induction on step ≤ cnt
  intro step; induction step with
  | zero =>
    intro _
    dsimp only [refGraftBuildOneTreeModel]
    refine ⟨fun _ h => by wr_omega, hs1, hs2, hs3, hs4, hs5, hs6, hs7, fun h => by wr_omega,
      fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl,
      fun _ h => by wr_omega⟩
  | succ step ih =>
    intro hstep
    obtain ⟨hval_prev, hr1, hr2, hr3, hr4, hr5, hr6, hr7, _, hunt_u, hunt_e, hunt_p, hproc⟩ := ih (by wr_omega)
    dsimp only [refGraftBuildOneTreeModel]
    wr_set cur := refGraftBuildOneTreeModel cap mX S_base localCap B p1.numV head cid
      cn.cnNode cn.cnNext leftL rightL blL bagFlat inXL inF1 p1.inBlk p1.mapV p1.compId
      ifaceLen ifaceFlat step 0 st
    wr_set es := refGraftChainAt cn.cnNext head step
    have hes_lt : es < cn.nCN := cn.hchain_lt cid hcid step (by wr_omega)
    have hes_max : es < maxNodes := lt_of_lt_of_le hes_lt (le_trans cn.hnCN_le hmax)
    have hes_u : mX + es < localCap := by wr_omega
    obtain ⟨ts, htsF, hts_eq⟩ := hcnNode_inF es hes_lt
    have hts_C : (C ∩ AT.bag ts).Nonempty :=
      ((cn.hunb_chain_iff cid hcid C hC ts).mp ⟨step, by wr_omega, hts_eq⟩).2
    have hts_notPref : ts ∉ Tpref := by
      have hmem_cn : ts ∈ compNodes G VG D Tpref X C := by
        simp only [compNodes, hunbC, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨htsF, hts_C⟩
      exact (compNodes_subtree_props hAT.1 hpref hne hmin hcolC).2.2.2 ts hmem_cn
    -- Every child ch of ts that is in chain(cid) appeared at some k' < step!
    have hchild_earlier : ∀ k' < cnt, ∀ ch : V,
        cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid ch →
        AT.tree.parent ch = some ts → k' < step := by
      intro k' hk' ch hch_eq hpar_ch
      have hch_lt := cn.hchain_lt cid hcid k' hk'
      obtain ⟨hi_s, heq_s⟩ := cn.hchain_expIdx_lt es hes_lt
      obtain ⟨hi_c, heq_c⟩ := cn.hchain_expIdx_lt _ hch_lt
      have htop := p1.hexp_topDown _ _ hi_s hi_c ts ch (heq_s.symm.trans hts_eq) (heq_c.symm.trans hch_eq) hpar_ch
      by_contra hge
      dsimp only [es, head] at htop
      by_cases heq_k : k' = step
      · subst heq_k; wr_omega
      · have := cn.hchain_strictDec cid hcid step k' (by wr_omega) hk'; wr_omega
    -- Freshness of es in cur.2
    have hes_ne_prev : ∀ j < step, es ≠ refGraftChainAt cn.cnNext head j := fun j hj hEq => by
      have h1 := cn.hchain_strictDec cid hcid j step hj (by wr_omega)
      dsimp only [es, head] at hEq; rw [← hEq] at h1; wr_omega
    have hfresh_es := hfresh_e step (by wr_omega)
    have hcur_es_u := hunt_u (mX + es) hes_u (fun j hj h => hes_ne_prev j hj (by wr_omega))
    have hcur_es_e := hunt_e es hes_max hes_ne_prev
    have hcur_es_bag0 : flatRow cur.2.2.2.2.2.1 B (mX + es) = List.replicate B 0 :=
      hcur_es_u.2.2.2.trans hfresh_es.2.2.2.2.1
    have hcur_es_xbag0 : flatRow cur.2.2.2.2.2.2.2 B es = List.replicate B 0 :=
      hcur_es_e.2.trans hfresh_es.2.2.2.2.2.2
    -- Characterize refGraftInterSet and refGraftFilterCompSet for ts
    have hts_row_len : (flatRow bagFlat B (nid ts)).length = B := by
      rw [hbag ts]; unfold encodeBagRow; rw [List.length_append, Finset.length_sort, List.length_replicate]
      have := (hbl ts).2; wr_omega
    have hts_row_get : ∀ (j : ℕ) (hj : j < (AT.bag ts).card),
        (flatRow bagFlat B (nid ts)).getD j 0 = ((AT.bag ts).sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact hj) := by
      intro j hj; rw [hbag ts]; unfold encodeBagRow
      have hlen : ((AT.bag ts).sort (· ≤ ·)).length = (AT.bag ts).card := Finset.length_sort _
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_replicate, hlen]; have := (hbl ts).2; wr_omega),
        List.getElem_append_left (by rw [hlen]; exact hj)]
    have hinter_eq : refGraftInterSet (flatRow bagFlat B (nid ts)) (flatRow ifaceFlat B cid)
        (blL.getD (nid ts) 0) (ifaceLen.getD cid 0) = AT.bag ts ∩ openNeigh G VG C := by
      unfold refGraftInterSet
      rw [(hbl ts).1, hbag ts, encodeBagRow, List.take_left' (Finset.length_sort _), hifC.2.2]
      ext x; simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_sort]
    have hfilt_eq : refGraftFilterCompSet (flatRow bagFlat B (nid ts)) inXL p1.mapV p1.compId
        (blL.getD (nid ts) 0) cid = AT.bag ts ∩ C := by
      rw [(hbl ts).1]
      ext x; simp only [refGraftFilterCompSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
      constructor
      · rintro ⟨j, ⟨hj, hv0, hvc⟩, rfl⟩
        have hmem_t : (flatRow bagFlat B (nid ts)).getD j 0 ∈ AT.bag ts := by
          rw [hts_row_get j hj]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hvVG : (flatRow bagFlat B (nid ts)).getD j 0 ∈ VG := hAT.1.1 ts hmem_t
        have hvX : (flatRow bagFlat B (nid ts)).getD j 0 ∉ X := by
          intro hx; rw [hinX _ (hVGn _ hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
        have hvFX : (flatRow bagFlat B (nid ts)).getD j 0 ∈ D.bags F \ X :=
          Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨ts, htsF, hmem_t⟩, hvX⟩
        have hpos := (p1.hmapV_pos_iff _ (hVGn _ hvVG)).mpr hvFX
        have hlt_v := (p1.hmapV_inv _ (hVGn _ hvVG) hpos).1
        rw [hcomp_get0 _ (by wr_omega)] at hvc
        exact ⟨hmem_t, (p1.hunb_vert_iff cid hcid C hC _ hvFX).mpr hvc⟩
      · rintro ⟨hxt, hxC⟩
        obtain ⟨hxVG, hxX⟩ := Finset.mem_sdiff.mp (hcolC.subset_vg_sdiff_X hAT.1 hpref hne hmin hxC)
        have hxFX : x ∈ D.bags F \ X := Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨ts, htsF, hxt⟩, hxX⟩
        have hpos := (p1.hmapV_pos_iff x (hVGn x hxVG)).mpr hxFX
        have hlt_x := (p1.hmapV_inv x (hVGn x hxVG) hpos).1
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxt)
        have hj' : j < (AT.bag ts).card := by rwa [Finset.length_sort] at hj
        refine ⟨j, ⟨hj', ?_, ?_⟩, (hts_row_get j hj').trans hjx⟩
        · rw [(hts_row_get j hj').trans hjx, hinX x (hVGn x hxVG), ite_eq_right_iff.mpr fun h => absurd h hxX]
        · rw [(hts_row_get j hj').trans hjx, hcomp_get0 _ (by wr_omega)]
          exact (p1.hunb_vert_iff cid hcid C hC x hxFX).mp hxC
    -- Helper: analyze a child slot `ch` (left or right of `ts`)
    have hch_classify : ∀ ch, ch = leftL.getD (nid ts) cap ∨ ch = rightL.getD (nid ts) cap →
        (ch < cap → 1 < inF1.getD ch 0 →
          ∃ k' < step, ∃ chV : V,
            nid chV = ch ∧ AT.tree.parent chV = some ts ∧
            inF1.getD ch 0 = mX + refGraftChainAt cn.cnNext head k' + 2 ∧
            cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid chV ∧
            ((flatRow cur.2.2.2.2.2.2.2 B (refGraftChainAt cn.cnNext head k')).take
              (cur.2.2.2.2.2.2.1.getD (refGraftChainAt cn.cnNext head k') 0)).toFinset =
              openNeigh G VG C ∩ D.bags (D.tree.subtree chV)) ∧
        (ch < cap → ¬ (1 < inF1.getD ch 0) → 0 < p1.inBlk.getD ch 0 →
          ∃ bIdx < nBlk, ∃ bV : V,
            p1.inBlk.getD ch 0 = bIdx + 1 ∧ blkL.getD bIdx 0 = nid bV ∧ nid bV = ch ∧
            AT.tree.parent bV = some ts ∧
            (p1.compId.getD (p1.numV + bIdx) 0 = cid ↔ bV ∈ assocBlockages G VG D Tpref X C)) := by
      intro ch hch_lr
      constructor
      · intro hch_cap hgt1
        obtain ⟨chV, hchV_nid, hchV_par⟩ : ∃ chV : V, nid chV = ch ∧ AT.tree.parent chV = some ts := by
          rcases hch_lr with rfl | rfl
          · exact hleft ts hch_cap
          · exact hright ts hch_cap
        rcases hinF1_of_V chV with ⟨k', hk', hkeq, hf1⟩ | ⟨_, hle1⟩
        · have hk'_lt : k' < step := hchild_earlier k' hk' chV hkeq hchV_par
          have hpr := hproc k' hk'_lt chV hkeq
          refine ⟨k', hk'_lt, chV, hchV_nid, hchV_par, hchV_nid ▸ hf1, hkeq, ?_⟩
          rw [hpr.1, hpr.2.2.1]
          ext v
          rw [List.mem_toFinset, encodeBagRow, List.take_left' (Finset.length_sort _), Finset.mem_sort]
        · rw [← hchV_nid] at hgt1; wr_omega
      · intro hch_cap hnotgt1 hblk_pos
        obtain ⟨chV, hchV_nid, hchV_par⟩ : ∃ chV : V, nid chV = ch ∧ AT.tree.parent chV = some ts := by
          rcases hch_lr with rfl | rfl
          · exact hleft ts hch_cap
          · exact hright ts hch_cap
        have hex_b : ∃ bIdx < nBlk, blkL.getD bIdx 0 = ch := by
          by_contra hno
          have h0 := p1.hinBlk_zero ch hch_cap (fun bIdx hb h => hno ⟨bIdx, hb, h⟩)
          wr_omega
        obtain ⟨bIdx, hbIdx, hb_eq⟩ := hex_b
        have hset := p1.hinBlk_set bIdx hbIdx; rw [hb_eq] at hset
        refine ⟨bIdx, hbIdx, chV, hset, hb_eq.trans hchV_nid.symm, hchV_nid, hchV_par, ?_⟩
        rw [hcomp_get0 (p1.numV + bIdx) (by wr_omega)]
        exact (p1.hunb_blk_iff cid hcid C hC bIdx hbIdx chV (hb_eq.trans hchV_nid.symm)).symm
    -- Exact XSub(ts) = S_X(ts) identity!
    wr_set XSub_ts := openNeigh G VG C ∩ D.bags (D.tree.subtree ts)
    wr_set S_X :=
      refGraftInterSet (flatRow bagFlat B (nid ts)) (flatRow ifaceFlat B cid)
        (blL.getD (nid ts) 0) (ifaceLen.getD cid 0) ∪
      (if leftL.getD (nid ts) cap < cap ∧ 1 < inF1.getD (leftL.getD (nid ts) cap) 0 then
         let chE := (inF1.getD (leftL.getD (nid ts) cap) 0 - 2) - mX
         ((flatRow cur.2.2.2.2.2.2.2 B chE).take (cur.2.2.2.2.2.2.1.getD chE 0)).toFinset
       else ∅) ∪
      (if rightL.getD (nid ts) cap < cap ∧ 1 < inF1.getD (rightL.getD (nid ts) cap) 0 then
         let chE := (inF1.getD (rightL.getD (nid ts) cap) 0 - 2) - mX
         ((flatRow cur.2.2.2.2.2.2.2 B chE).take (cur.2.2.2.2.2.2.1.getD chE 0)).toFinset
       else ∅)
    have hSX_eq_XSub : S_X = XSub_ts := by
      ext x
      simp only [S_X, XSub_ts, Finset.mem_union, hinter_eq, Finset.mem_inter]
      constructor
      · rintro ((⟨hxt, hxN⟩ | hxL) | hxR)
        · exact ⟨hxN, (D.mem_bags_iff).mpr ⟨ts, D.tree.self_mem_subtree ts, hxt⟩⟩
        · split_ifs at hxL with hL
          · obtain ⟨k', hk', chV, hnid, hpar, hf1, _, hset⟩ :=
              (hch_classify _ (Or.inl rfl)).1 hL.1 hL.2
            have hchE : (inF1.getD (leftL.getD (nid ts) cap) 0 - 2) - mX = refGraftChainAt cn.cnNext head k' := by
              rw [hf1]; wr_omega
            rw [hchE, hset, Finset.mem_inter] at hxL
            refine ⟨hxL.1, ?_⟩
            obtain ⟨s, hsSub, hxs⟩ := (D.mem_bags_iff).mp hxL.2
            exact (D.mem_bags_iff).mpr ⟨s, (D.tree.mem_subtree_iff).mpr
              (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpar) ((D.tree.mem_subtree_iff).mp hsSub)), hxs⟩
          · cases hxL
        · split_ifs at hxR with hR
          · obtain ⟨k', hk', chV, hnid, hpar, hf1, _, hset⟩ :=
              (hch_classify _ (Or.inr rfl)).1 hR.1 hR.2
            have hchE : (inF1.getD (rightL.getD (nid ts) cap) 0 - 2) - mX = refGraftChainAt cn.cnNext head k' := by
              rw [hf1]; wr_omega
            rw [hchE, hset, Finset.mem_inter] at hxR
            refine ⟨hxR.1, ?_⟩
            obtain ⟨s, hsSub, hxs⟩ := (D.mem_bags_iff).mp hxR.2
            exact (D.mem_bags_iff).mpr ⟨s, (D.tree.mem_subtree_iff).mpr
              (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpar) ((D.tree.mem_subtree_iff).mp hsSub)), hxs⟩
          · cases hxR
      · rintro ⟨hxN, hxSub⟩
        rcases (refGraft_openNeigh_mem_subtree_iff hAT.1 hpref hne hmin hcolC hunbC htsF hts_C hxN).mp hxSub with
          hxt | ⟨chV, hch_child, hchF, hchC, hxChSub⟩
        · exact Or.inl (Or.inl ⟨hxt, hxN⟩)
        · have hch_par : AT.tree.parent chV = some ts := (D.tree.mem_children_iff).mp hch_child
          obtain ⟨k', hk', hkeq⟩ := (cn.hunb_chain_iff cid hcid C hC chV).mpr ⟨hchF, hchC⟩
          have hch_f1 : inF1.getD (nid chV) 0 = mX + refGraftChainAt cn.cnNext head k' + 2 := by
            rcases hinF1_of_V chV with ⟨k'', hk'', hkeq'', hf1⟩ | ⟨hno, _⟩
            · have := hcnNode_inj cid hcid k' k'' hk' hk'' (hkeq.trans hkeq''.symm); subst this; exact hf1
            · exact absurd hkeq (hno k' hk')
          rcases hch ts chV hch_par with hL_eq | hR_eq
          · left; right
            have hL_cond : leftL.getD (nid ts) cap < cap ∧ 1 < inF1.getD (leftL.getD (nid ts) cap) 0 := by
              rw [← hL_eq]; exact ⟨hlt chV, by wr_omega⟩
            simp only [hL_cond]
            obtain ⟨k'', hk'', chV', hnid', _, hf1', _, hset⟩ :=
              (hch_classify _ (Or.inl rfl)).1 hL_cond.1 hL_cond.2
            have hchV_eq : chV' = chV := hinj (hnid'.trans hL_eq.symm)
            subst hchV_eq
            have hchE : (inF1.getD (leftL.getD (nid ts) cap) 0 - 2) - mX = refGraftChainAt cn.cnNext head k'' := by
              rw [hf1']; wr_omega
            rw [hchE, hset]; exact Finset.mem_inter.mpr ⟨hxN, hxChSub⟩
          · right
            have hR_cond : rightL.getD (nid ts) cap < cap ∧ 1 < inF1.getD (rightL.getD (nid ts) cap) 0 := by
              rw [← hR_eq]; exact ⟨hlt chV, by wr_omega⟩
            simp only [hR_cond]
            obtain ⟨k'', hk'', chV', hnid', _, hf1', _, hset⟩ :=
              (hch_classify _ (Or.inr rfl)).1 hR_cond.1 hR_cond.2
            have hchV_eq : chV' = chV := hinj (hnid'.trans hR_eq.symm)
            subst hchV_eq
            have hchE : (inF1.getD (rightL.getD (nid ts) cap) 0 - 2) - mX = refGraftChainAt cn.cnNext head k'' := by
              rw [hf1']; wr_omega
            rw [hchE, hset]; exact Finset.mem_inter.mpr ⟨hxN, hxChSub⟩
    -- Width bound: (compBag C ts).card ≤ B (in fact < (AT.bag ts).card ≤ B by lemma_5_11)
    have hcompBag_le : (compBag G VG D Tpref X C ts).card ≤ B := by
      have hts_cn : ts ∈ compNodes G VG D Tpref X C := by
        simp only [compNodes, hunbC, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨htsF, hts_C⟩
      have hC_in_cc : C ∈ collectedComps G VG D Tpref X := (mem_collectedComps_iff hAT.1 hpref hne hmin).mpr hcolC
      have hlt_card : (compBag G VG D Tpref X C ts).card < (D.bag ts).card :=
        ((lemma_5_11 hAT.1 hpref hne hmin).1 C hC_in_cc ⟨ts, hts_cn⟩).1 htsF
      have hle_B : (D.bag ts).card ≤ B := (hbl ts).2
      wr_omega
    have hSX_union_eq : S_X ∪ refGraftFilterCompSet (flatRow bagFlat B (nid ts)) inXL p1.mapV p1.compId
        (blL.getD (nid ts) 0) cid = compBag G VG D Tpref X C ts := by
      rw [hSX_eq_XSub, hfilt_eq, refGraft_compBag_eq_union_subtree hunbC htsF, Finset.union_comm]
    have hXSub_le : XSub_ts.card ≤ B := by
      have hsub : XSub_ts ⊆ compBag G VG D Tpref X C ts := by
        rw [refGraft_compBag_eq_union_subtree hunbC htsF]; exact Finset.subset_union_right
      exact le_trans (Finset.card_le_card hsub) hcompBag_le
    -- Prove RefGraftOneNodeValid at step!
    have hvalid_s : RefGraftOneNodeValid cap mX S_base localCap B p1.numV maxNodes p1.numComps es cid
        cn.cnNode leftL rightL blL bagFlat inXL inF1 p1.inBlk p1.mapV p1.compId ifaceLen ifaceFlat cur.2 := by
      dsimp only [RefGraftOneNodeValid]
      rw [hts_eq]
      refine ⟨hes_max, hes_u, hlt ts, hcid, by rw [(hbl ts).1]; exact (hbl ts).2, by rw [hifC.1]; exact hifC.2.1,
        hr1, hr2, hr3, hr4, hr5, hr6, hr7, hcur_es_xbag0, hcur_es_bag0, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [(hbl ts).1] at hj
        have hv_bag : (flatRow bagFlat B (nid ts)).getD j 0 ∈ AT.bag ts := by
          rw [hts_row_get j hj]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hvVG : (flatRow bagFlat B (nid ts)).getD j 0 ∈ VG := hAT.1.1 ts hv_bag
        refine ⟨by rw [hinX_len]; exact hVGn _ hvVG, fun hv0 => ?_⟩
        have hvX : (flatRow bagFlat B (nid ts)).getD j 0 ∉ X := by
          intro hx; rw [hinX _ (hVGn _ hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
        have hvFX : (flatRow bagFlat B (nid ts)).getD j 0 ∈ D.bags F \ X :=
          Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨ts, htsF, hv_bag⟩, hvX⟩
        have hpos := (p1.hmapV_pos_iff _ (hVGn _ hvVG)).mpr hvFX
        have hlt_v := (p1.hmapV_inv _ (hVGn _ hvVG) hpos).1
        exact ⟨hpos, by rw [p1.hcompId_len]; wr_omega⟩
      · rw [hinter_eq]
        exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hbl ts).2
      · intro ch hch_mem
        have hch_lr : ch = leftL.getD (nid ts) cap ∨ ch = rightL.getD (nid ts) cap := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hch_mem; exact hch_mem
        constructor
        · intro hch_cap hgt1
          obtain ⟨k', hk', chV, _, _, hf1, hkeq, _⟩ := (hch_classify ch hch_lr).1 hch_cap hgt1
          have hk'_lt : refGraftChainAt cn.cnNext head k' < cn.nCN := cn.hchain_lt cid hcid k' (by wr_omega)
          have hk'_max : refGraftChainAt cn.cnNext head k' < maxNodes :=
            lt_of_lt_of_le hk'_lt (le_trans cn.hnCN_le hmax)
          have hpr := hproc k' hk' chV hkeq
          refine ⟨by rw [hf1]; wr_omega, by rw [hf1]; wr_omega, by rw [hf1]; wr_omega, ?_, ?_⟩
          · intro hEq; rw [hf1] at hEq
            have hch_eq : refGraftChainAt cn.cnNext head k' = es := by wr_omega
            exact hes_ne_prev k' hk' hch_eq.symm
          · have hchE : (inF1.getD ch 0 - 2) - mX = refGraftChainAt cn.cnNext head k' := by rw [hf1]; wr_omega
            rw [hchE, hpr.1]; exact hpr.2.1
        · intro hch_cap hnotgt1 hblk_pos
          obtain ⟨bIdx, hbIdx, _, hset, _, _, _, _⟩ := (hch_classify ch hch_lr).2 hch_cap hnotgt1 hblk_pos
          rw [hset, p1.hcompId_len]; wr_omega
      · rw [hSX_union_eq]; exact hcompBag_le
    -- Characterize the attached children of `mX + es` in `r2`!
    let chOpt : ℕ → Option ℕ := fun ch =>
      if ch < cap then
        if 1 < inF1.getD ch 0 then some (inF1.getD ch 0 - 2)
        else if 0 < p1.inBlk.getD ch 0 ∧ p1.compId.getD (p1.numV + (p1.inBlk.getD ch 0 - 1)) 0 = cid then
          some (S_base + (p1.inBlk.getD ch 0 - 1))
        else none
      else none
    have hchOpt_iff : ∀ ch, ch = leftL.getD (nid ts) cap ∨ ch = rightL.getD (nid ts) cap →
        ∀ chU, chOpt ch = some chU ↔
          (∃ k' < cnt, ∃ chV : V, nid chV = ch ∧ AT.tree.parent chV = some ts ∧
            chU = mX + refGraftChainAt cn.cnNext head k' ∧
            cn.cnNode.getD (refGraftChainAt cn.cnNext head k') 0 = nid chV) ∨
          (∃ bIdx < nBlk, ∃ bV : V, nid bV = ch ∧ AT.tree.parent bV = some ts ∧
            chU = S_base + bIdx ∧ blkL.getD bIdx 0 = nid bV ∧ bV ∈ assocBlockages G VG D Tpref X C) := by
      intro ch hch_lr chU
      dsimp only [chOpt]
      constructor
      · intro hEq
        by_cases h1 : ch < cap
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h] at hEq
          by_cases h2 : 1 < inF1.getD ch 0
          · rw [ite_eq_left_iff.mpr fun h => absurd h2 h] at hEq
            obtain ⟨k', hk', chV, hnid, hpar, hf1, hkeq, _⟩ := (hch_classify ch hch_lr).1 h1 h2
            exact Or.inl ⟨k', by wr_omega, chV, hnid, hpar, (Option.some.inj hEq).symm.trans (by rw [hf1]; wr_omega), hkeq⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h h2] at hEq
            by_cases h3 : 0 < p1.inBlk.getD ch 0 ∧ p1.compId.getD (p1.numV + (p1.inBlk.getD ch 0 - 1)) 0 = cid
            · rw [ite_eq_left_iff.mpr fun h => absurd h3 h] at hEq
              obtain ⟨bIdx, hbIdx, bV, hset, hbeq, hnid, hpar, hiff⟩ := (hch_classify ch hch_lr).2 h1 h2 h3.1
              have hbIdx_eq : p1.inBlk.getD ch 0 - 1 = bIdx := by rw [hset]; wr_omega
              exact Or.inr ⟨bIdx, hbIdx, bV, hnid, hpar, (Option.some.inj hEq).symm.trans (by rw [hbIdx_eq]),
                hbeq, hiff.mp (hbIdx_eq ▸ h3.2)⟩
            · rw [ite_eq_right_iff.mpr fun h => absurd h h3] at hEq; cases hEq
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1] at hEq; cases hEq
      · rintro (⟨k', hk', chV, hnid, _, rfl, hkeq⟩ | ⟨bIdx, hbIdx, bV, hnid, _, rfl, hbeq, hbA⟩)
        · have hch_cap : ch < cap := hnid ▸ hlt chV
          have hch_f1 : inF1.getD ch 0 = mX + refGraftChainAt cn.cnNext head k' + 2 := by
            rw [← hnid]
            rcases hinF1_of_V chV with ⟨k'', hk'', hkeq'', hf1⟩ | ⟨hno, _⟩
            · have := hcnNode_inj cid hcid k' k'' hk' hk'' (hkeq.trans hkeq''.symm); subst this; exact hf1
            · exact absurd hkeq (hno k' hk')
          simp only [hch_cap, show 1 < inF1.getD ch 0 by wr_omega, ↓reduceIte]
          congr 1; wr_omega
        · have hch_cap : ch < cap := hnid ▸ hlt bV
          have hb_notF : bV ∉ F := (D.tree.mem_appendices_iff.mp
            ((appendices_exploration_eq_blockages G VG hpref hne X).symm ▸ (by
              simp only [assocBlockages, hunbC, ↓reduceIte, Finset.mem_filter] at hbA; exact hbA.1))).1
          have hnotgt1 : ¬ 1 < inF1.getD ch 0 := by
            rw [← hnid]
            rcases hinF1_of_V bV with ⟨k', hk', hkeq, _⟩ | ⟨_, hle1⟩
            · obtain ⟨t', ht'F, ht'_eq⟩ := hcnNode_inF _ (cn.hchain_lt cid hcid k' hk')
              have : bV = t' := hinj (hkeq.symm.trans ht'_eq)
              exact absurd (this ▸ ht'F) hb_notF
            · wr_omega
          have hset : p1.inBlk.getD ch 0 = bIdx + 1 := by rw [← hnid, ← hbeq]; exact p1.hinBlk_set bIdx hbIdx
          have hcb : p1.compId.getD (p1.numV + (p1.inBlk.getD ch 0 - 1)) 0 = cid := by
            rw [hset, Nat.add_sub_cancel, hcomp_get0 (p1.numV + bIdx) (by wr_omega)]
            exact (p1.hunb_blk_iff cid hcid C hC bIdx hbIdx bV hbeq).mp hbA
          simp only [hch_cap, hnotgt1, show 0 < p1.inBlk.getD ch 0 by wr_omega, hcb, and_self, ↓reduceIte]
          congr 1; wr_omega
    -- Distinctness of left and right attached children (since leftL[ts] ≠ rightL[ts])
    have hLR_disj : ∀ u1 u2, chOpt (leftL.getD (nid ts) cap) = some u1 →
        chOpt (rightL.getD (nid ts) cap) = some u2 → u1 ≠ u2 := by
      intro u1 u2 h1 h2 hEq
      subst hEq
      have h1' := (hchOpt_iff _ (Or.inl rfl) u1).mp h1
      have h2' := (hchOpt_iff _ (Or.inr rfl) u1).mp h2
      rcases h1' with ⟨k1, hk1, ch1, hnid1, _, hu1, hkeq1⟩ | ⟨b1, hb1, ch1, hnid1, _, hu1, hb1eq, _⟩
      · rcases h2' with ⟨k2, hk2, ch2, hnid2, _, hu2, hkeq2⟩ | ⟨b2, hb2, ch2, hnid2, _, hu2, _, _⟩
        · have he_eq : refGraftChainAt cn.cnNext head k1 = refGraftChainAt cn.cnNext head k2 := by wr_omega
          have : nid ch1 = nid ch2 := hkeq1.symm.trans (he_eq ▸ hkeq2)
          exact hdisj ts (hnid1 ▸ hlt ch1) (hnid2 ▸ hlt ch2) (hnid1.symm.trans (this.trans hnid2))
        · have : refGraftChainAt cn.cnNext head k1 < cn.nCN := cn.hchain_lt cid hcid k1 hk1; wr_omega
      · rcases h2' with ⟨k2, hk2, _, _, _, hu2, _⟩ | ⟨b2, hb2, ch2, hnid2, _, hu2, hb2eq, _⟩
        · have : refGraftChainAt cn.cnNext head k2 < cn.nCN := cn.hchain_lt cid hcid k2 hk2; wr_omega
        · have hb_eq : b1 = b2 := by wr_omega
          subst hb_eq
          have : nid ch1 = nid ch2 := hb1eq.symm.trans hb2eq
          exact hdisj ts (hnid1 ▸ hlt ch1) (hnid2 ▸ hlt ch2) (hnid1.symm.trans (this.trans hnid2))
    -- Branch hypotheses for `refGraft_processChild_step`
    have hbr1_of : ∀ ch, ch = leftL.getD (nid ts) cap ∨ ch = rightL.getD (nid ts) cap →
        ch < cap → 1 < inF1.getD ch 0 →
        let chU := inF1.getD ch 0 - 2
        let chE := chU - mX
        chU < localCap ∧ chE < maxNodes ∧ chE ≠ es ∧ cur.2.2.2.2.2.2.1.getD chE 0 ≤ B ∧
        ((flatRow cur.2.2.2.2.2.2.2 B chE).take (cur.2.2.2.2.2.2.1.getD chE 0)).toFinset ⊆ XSub_ts := by
      intro ch hch_lr hch_cap hgt1
      obtain ⟨k', hk', chV, _, hpar, hf1, hkeq, hset⟩ := (hch_classify ch hch_lr).1 hch_cap hgt1
      have hk'_lt : refGraftChainAt cn.cnNext head k' < cn.nCN := cn.hchain_lt cid hcid k' (by wr_omega)
      have hk'_max : refGraftChainAt cn.cnNext head k' < maxNodes :=
        lt_of_lt_of_le hk'_lt (le_trans cn.hnCN_le hmax)
      have hchE_eq : (inF1.getD ch 0 - 2) - mX = refGraftChainAt cn.cnNext head k' := by rw [hf1]; wr_omega
      have hpr := hproc k' hk' chV hkeq
      refine ⟨by rw [hf1]; wr_omega, by rw [hchE_eq]; exact hk'_max,
        by rw [hchE_eq]; exact fun h => hes_ne_prev k' hk' h.symm,
        by rw [hchE_eq, hpr.1]; exact hpr.2.1, ?_⟩
      rw [hchE_eq, hset]
      intro v hv; obtain ⟨hvN, hvS⟩ := Finset.mem_inter.mp hv
      obtain ⟨s, hs, hvs⟩ := (D.mem_bags_iff).mp hvS
      exact Finset.mem_inter.mpr ⟨hvN, (D.mem_bags_iff).mpr ⟨s,
        (D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpar)
          ((D.tree.mem_subtree_iff).mp hs)), hvs⟩⟩
    have hbr2_of : ∀ ch, ch = leftL.getD (nid ts) cap ∨ ch = rightL.getD (nid ts) cap →
        ch < cap → ¬ 1 < inF1.getD ch 0 → 0 < p1.inBlk.getD ch 0 →
        S_base + (p1.inBlk.getD ch 0 - 1) < localCap := by
      intro ch hch_lr hch_cap hgt1 hblk_pos
      obtain ⟨bIdx, hbIdx, _, hset, _, _, _, _⟩ := (hch_classify ch hch_lr).2 hch_cap hgt1 hblk_pos
      rw [hset, Nat.add_sub_cancel]
      exact lt_of_lt_of_le (Nat.add_lt_add_left hbIdx S_base) hlocalCap
    -- Now evaluate `refGraftBuildOneNodeModel` via standalone `refGraft_buildOneNode_eval`!
    have hS0_sub : AT.bag ts ∩ openNeigh G VG C ⊆ XSub_ts := by
      intro v hv; obtain ⟨hvt, hvN⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨hvN, (D.mem_bags_iff).mpr ⟨ts, D.tree.self_mem_subtree ts, hvt⟩⟩
    have hns := refGraft_buildOneNode_eval cap mX S_base localCap B p1.numV maxNodes es cid (nid ts)
      cn.cnNode leftL rightL blL bagFlat inXL inF1 p1.inBlk p1.mapV p1.compId ifaceLen ifaceFlat cur.2
      (AT.bag ts ∩ openNeigh G VG C) (AT.bag ts ∩ C) XSub_ts (compBag G VG D Tpref X C ts)
      hts_eq hes_max hes_u hr1 hr2 hr3 hr4 hr5 hr6 hr7
      (hcur_es_u.1.trans hfresh_es.2.1) (hcur_es_u.2.1.trans hfresh_es.2.2.1)
      hcur_es_bag0 hcur_es_xbag0
      (by rw [hts_row_len, (hbl ts).1]; exact (hbl ts).2)
      hinter_eq (le_trans (Finset.card_le_card Finset.inter_subset_left) (hbl ts).2) hS0_sub hfilt_eq
      (by rw [← hSX_eq_XSub]; dsimp only [S_X]; rw [hinter_eq])
      (by rw [refGraft_compBag_eq_union_subtree hunbC htsF, Finset.inter_comm])
      hXSub_le hcompBag_le hbr1_of hbr2_of hLR_disj
    -- Assemble all step+1 obligations!
    refine ⟨?_, hns.1, hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2.1, hns.2.2.2.2.2.1, hns.2.2.2.2.2.2.1,
      fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjs : j < step
      · exact hval_prev j hjs
      · have hj_eq : j = step := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.not_lt.mp hjs)
        subst j
        exact hvalid_s
    · intro u hu hne
      have hne_s : u ≠ mX + es := hne step (Nat.lt_succ_self step)
      have hprev := hunt_u u hu (fun j hj => hne j (Nat.lt_succ_of_lt hj))
      have hstep_u := hns.2.2.2.2.2.2.2.1 u hu hne_s
      exact ⟨hstep_u.1.trans hprev.1, hstep_u.2.1.trans hprev.2.1,
        hstep_u.2.2.1.trans hprev.2.2.1, hstep_u.2.2.2.trans hprev.2.2.2⟩
    · intro e' he' hne
      have hne_s : e' ≠ es := hne step (Nat.lt_succ_self step)
      have hprev := hunt_e e' he' (fun j hj => hne j (Nat.lt_succ_of_lt hj))
      have hstep_e := hns.2.2.2.2.2.2.2.2.1 e' he' hne_s
      exact ⟨hstep_e.1.trans hprev.1, hstep_e.2.trans hprev.2⟩
    · intro u hu hno
      rw [hns.2.2.2.2.2.2.2.2.2.1 u hu]
      have hnot_att : ¬ (chOpt (leftL.getD (nid ts) cap) = some u ∨ chOpt (rightL.getD (nid ts) cap) = some u) := by
        have hno_s := hno step (Nat.lt_succ_self step) ts hts_eq
        rintro (hL | hR)
        · rcases (hchOpt_iff _ (Or.inl rfl) u).mp hL with
            ⟨k', hk', chV, _, hpar, hu_eq, hkeq⟩ | ⟨bIdx, hbIdx, bV, _, hpar, hu_eq, hbeq, hbA⟩
          · exact hno_s.1 k' hk' chV hkeq hpar hu_eq
          · exact hno_s.2 bIdx hbIdx bV hbeq hbA hpar hu_eq
        · rcases (hchOpt_iff _ (Or.inr rfl) u).mp hR with
            ⟨k', hk', chV, _, hpar, hu_eq, hkeq⟩ | ⟨bIdx, hbIdx, bV, _, hpar, hu_eq, hbeq, hbA⟩
          · exact hno_s.1 k' hk' chV hkeq hpar hu_eq
          · exact hno_s.2 bIdx hbIdx bV hbeq hbA hpar hu_eq
      dsimp only [chOpt] at hnot_att
      simp only [hnot_att, ↓reduceIte]
      exact hunt_p u hu (fun j hj => hno j (Nat.lt_succ_of_lt hj))
    · intro j hj t ht_eq
      have hmX_lt_loc : ∀ e < cn.nCN, mX + e < localCap := fun e he =>
        lt_of_lt_of_le (Nat.add_lt_add_left he mX) (le_trans hS_base (le_trans (Nat.le_add_right _ _) hlocalCap))
      have hmX_ne_S : ∀ e < cn.nCN, ∀ bIdx, mX + e ≠ S_base + bIdx := fun e he bIdx =>
        Nat.ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left he mX) (le_trans hS_base (Nat.le_add_right _ _)))
      have hS_lt_loc : ∀ bIdx < nBlk, S_base + bIdx < localCap := fun bIdx hb =>
        lt_of_lt_of_le (Nat.add_lt_add_left hb S_base) hlocalCap
      by_cases hjs : j < step
      · let ej := refGraftChainAt cn.cnNext head j
        have hej_lt : ej < cn.nCN := cn.hchain_lt cid hcid j (lt_of_lt_of_le hj hstep)
        have hej_max : ej < maxNodes := lt_of_lt_of_le hej_lt (le_trans cn.hnCN_le hmax)
        have hej_u : mX + ej < localCap := hmX_lt_loc ej hej_lt
        have hej_ne : ej ≠ es := fun h => hes_ne_prev j hjs h.symm
        have hej_u_ne : mX + ej ≠ mX + es := fun h => hej_ne (Nat.add_left_cancel h)
        have hpr := hproc j hjs t ht_eq
        have hst_e := hns.2.2.2.2.2.2.2.2.1 ej hej_max hej_ne
        have hst_u := hns.2.2.2.2.2.2.2.1 (mX + ej) hej_u hej_u_ne
        have ht_ne_ts : t ≠ ts := fun h => by
          have hj_eq_s := hcnNode_inj cid hcid j step (lt_of_lt_of_le hj hstep) (lt_of_lt_of_le (Nat.lt_succ_self step) hstep)
            (ht_eq.trans (h ▸ hts_eq.symm))
          exact Nat.ne_of_lt hjs hj_eq_s
        refine ⟨hst_e.1.trans hpr.1, hpr.2.1, hst_e.2.trans hpr.2.2.1,
          hst_u.2.2.1.trans hpr.2.2.2.1, hst_u.2.2.2.trans hpr.2.2.2.2.1,
          by rw [hst_u.1, hst_u.2.1]; exact hpr.2.2.2.2.2.1,
          fun chU hchU => by rw [hst_u.1, hst_u.2.1]; exact hpr.2.2.2.2.2.2.1 chU hchU, ?_, ?_⟩
        · intro k' hk' ch hkeq hpar
          have hk'_lt : refGraftChainAt cn.cnNext head k' < cn.nCN := cn.hchain_lt cid hcid k' hk'
          have hk'_u : mX + refGraftChainAt cn.cnNext head k' < localCap := hmX_lt_loc _ hk'_lt
          rw [hns.2.2.2.2.2.2.2.2.2.1 _ hk'_u]
          have hnot_s : ¬ (chOpt (leftL.getD (nid ts) cap) = some (mX + refGraftChainAt cn.cnNext head k') ∨
              chOpt (rightL.getD (nid ts) cap) = some (mX + refGraftChainAt cn.cnNext head k')) := by
            rintro (hL | hR)
            · rcases (hchOpt_iff _ (Or.inl rfl) _).mp hL with
                ⟨k'', hk'', ch', _, hpar', hu_eq, hkeq'⟩ | ⟨bIdx', _, _, _, _, hu_eq, _, _⟩
              · have heq_k := Nat.add_left_cancel hu_eq
                have hch_eq : ch = ch' := hinj (hkeq.symm.trans (heq_k ▸ hkeq'))
                rw [hch_eq, hpar'] at hpar; exact ht_ne_ts (Option.some.inj hpar).symm
              · exact hmX_ne_S _ hk'_lt bIdx' hu_eq
            · rcases (hchOpt_iff _ (Or.inr rfl) _).mp hR with
                ⟨k'', hk'', ch', _, hpar', hu_eq, hkeq'⟩ | ⟨bIdx', _, _, _, _, hu_eq, _, _⟩
              · have heq_k := Nat.add_left_cancel hu_eq
                have hch_eq : ch = ch' := hinj (hkeq.symm.trans (heq_k ▸ hkeq'))
                rw [hch_eq, hpar'] at hpar; exact ht_ne_ts (Option.some.inj hpar).symm
              · exact hmX_ne_S _ hk'_lt bIdx' hu_eq
          dsimp only [chOpt] at hnot_s
          simp only [hnot_s, ↓reduceIte]
          exact hpr.2.2.2.2.2.2.2.1 k' hk' ch hkeq hpar
        · intro bIdx hbIdx b hbeq hbA hpar
          rw [hns.2.2.2.2.2.2.2.2.2.1 _ (hS_lt_loc bIdx hbIdx)]
          have hnot_s : ¬ (chOpt (leftL.getD (nid ts) cap) = some (S_base + bIdx) ∨
              chOpt (rightL.getD (nid ts) cap) = some (S_base + bIdx)) := by
            rintro (hL | hR)
            · rcases (hchOpt_iff _ (Or.inl rfl) _).mp hL with
                ⟨k'', hk'', _, _, _, hu_eq, _⟩ | ⟨bIdx', _, b', _, hpar', hu_eq, hb'eq, _⟩
              · exact hmX_ne_S _ (cn.hchain_lt cid hcid k'' hk'') bIdx hu_eq.symm
              · have hb_eq := Nat.add_left_cancel hu_eq
                subst hb_eq
                have : b = b' := hinj (hbeq.symm.trans hb'eq)
                rw [this, hpar'] at hpar; exact ht_ne_ts (Option.some.inj hpar).symm
            · rcases (hchOpt_iff _ (Or.inr rfl) _).mp hR with
                ⟨k'', hk'', _, _, _, hu_eq, _⟩ | ⟨bIdx', _, b', _, hpar', hu_eq, hb'eq, _⟩
              · exact hmX_ne_S _ (cn.hchain_lt cid hcid k'' hk'') bIdx hu_eq.symm
              · have hb_eq := Nat.add_left_cancel hu_eq
                subst hb_eq
                have : b = b' := hinj (hbeq.symm.trans hb'eq)
                rw [this, hpar'] at hpar; exact ht_ne_ts (Option.some.inj hpar).symm
          dsimp only [chOpt] at hnot_s
          simp only [hnot_s, ↓reduceIte]
          exact hpr.2.2.2.2.2.2.2.2 bIdx hbIdx b hbeq hbA hpar
      · have hj_eq : j = step := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.not_lt.mp hjs)
        subst j
        have ht_eq' : t = ts := hinj (ht_eq.symm.trans hts_eq)
        subst t
        refine ⟨hns.2.2.2.2.2.2.2.2.2.2.1, hXSub_le, hns.2.2.2.2.2.2.2.2.2.2.2.1,
          hns.2.2.2.2.2.2.2.2.2.2.2.2.1, hns.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hns.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun chU hchU => ?_, ?_, ?_⟩
        · rw [hns.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 chU hchU]
          constructor
          · rintro (hL | hR)
            · rcases (hchOpt_iff _ (Or.inl rfl) chU).mp hL with
                ⟨k', hk', chV, _, hpar, hu_eq, hkeq⟩ | ⟨bIdx, hbIdx, bV, _, hpar, hu_eq, hbeq, hbA⟩
              · exact Or.inl ⟨k', hk', chV, hu_eq, hkeq, hpar⟩
              · exact Or.inr ⟨bIdx, hbIdx, bV, hu_eq, hbeq, hbA, hpar⟩
            · rcases (hchOpt_iff _ (Or.inr rfl) chU).mp hR with
                ⟨k', hk', chV, _, hpar, hu_eq, hkeq⟩ | ⟨bIdx, hbIdx, bV, _, hpar, hu_eq, hbeq, hbA⟩
              · exact Or.inl ⟨k', hk', chV, hu_eq, hkeq, hpar⟩
              · exact Or.inr ⟨bIdx, hbIdx, bV, hu_eq, hbeq, hbA, hpar⟩
          · rintro (⟨k', hk', chV, rfl, hkeq, hpar⟩ | ⟨bIdx, hbIdx, bV, rfl, hbeq, hbA, hpar⟩)
            · rcases hch ts chV hpar with hL | hR
              · exact Or.inl ((hchOpt_iff _ (Or.inl rfl) _).mpr (Or.inl ⟨k', hk', chV, hL, hpar, rfl, hkeq⟩))
              · exact Or.inr ((hchOpt_iff _ (Or.inr rfl) _).mpr (Or.inl ⟨k', hk', chV, hR, hpar, rfl, hkeq⟩))
            · rcases hch ts bV hpar with hL | hR
              · exact Or.inl ((hchOpt_iff _ (Or.inl rfl) _).mpr (Or.inr ⟨bIdx, hbIdx, bV, hL, hpar, rfl, hbeq, hbA⟩))
              · exact Or.inr ((hchOpt_iff _ (Or.inr rfl) _).mpr (Or.inr ⟨bIdx, hbIdx, bV, hR, hpar, rfl, hbeq, hbA⟩))
        · intro k' hk' ch hkeq hpar
          have hk'_u : mX + refGraftChainAt cn.cnNext head k' < localCap :=
            hmX_lt_loc _ (cn.hchain_lt cid hcid k' hk')
          rw [hns.2.2.2.2.2.2.2.2.2.1 _ hk'_u]
          have hor : chOpt (leftL.getD (nid ts) cap) = some (mX + refGraftChainAt cn.cnNext head k') ∨
              chOpt (rightL.getD (nid ts) cap) = some (mX + refGraftChainAt cn.cnNext head k') := by
            rcases hch ts ch hpar with hL | hR
            · exact Or.inl ((hchOpt_iff _ (Or.inl rfl) _).mpr (Or.inl ⟨k', hk', ch, hL, hpar, rfl, hkeq⟩))
            · exact Or.inr ((hchOpt_iff _ (Or.inr rfl) _).mpr (Or.inl ⟨k', hk', ch, hR, hpar, rfl, hkeq⟩))
          dsimp only [chOpt] at hor
          simp only [hor, ↓reduceIte]
          rfl
        · intro bIdx hbIdx b hbeq hbA hpar
          rw [hns.2.2.2.2.2.2.2.2.2.1 _ (hS_lt_loc bIdx hbIdx)]
          have hor : chOpt (leftL.getD (nid ts) cap) = some (S_base + bIdx) ∨
              chOpt (rightL.getD (nid ts) cap) = some (S_base + bIdx) := by
            rcases hch ts b hpar with hL | hR
            · exact Or.inl ((hchOpt_iff _ (Or.inl rfl) _).mpr (Or.inr ⟨bIdx, hbIdx, b, hL, hpar, rfl, hbeq, hbA⟩))
            · exact Or.inr ((hchOpt_iff _ (Or.inr rfl) _).mpr (Or.inr ⟨bIdx, hbIdx, b, hR, hpar, rfl, hbeq, hbA⟩))
          dsimp only [chOpt] at hor
          simp only [hor, ↓reduceIte]
          rfl

end RefGraftBuildCompTreesBridge

end MinorDecomp.Dyn
