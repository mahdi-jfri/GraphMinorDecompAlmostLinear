module

public import MinorDecomp.Dyn.WramRefineGraftBridge2b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b-2 Pure Semantic Bridge Helpers (`WramRefineGraftBridge2c`)

Defines the Phase 2b-2 semantic output structure `RefGraftPhase2bOut` and proves the single-step
semantic helper lemmas (`refGraftMarkCNModel_getD`, `refGraftAttachModel_getD`,
`encodeBagRow_eq_of_props`, `refGraft_processChild_step`, `refGraft_buildNodeBag_step`,
`refGraft_twoChild_attach`, and `refGraft_buildOneNode_eval`) used by `WramRefineGraftBridge2d`
and `WramRefineGraftBridge2e`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 2: Phase 2b-2 — Component-Tree Builder (`refGraftBuildCompTreesModel`) -/

section RefGraftBuildCompTreesBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: exact `getD` behavior of `refGraftMarkCNModel` when the `cnNode` values along the
chain `0 .. cnt - 1` are pairwise distinct. -/
lemma refGraftMarkCNModel_getD
    {cnNode cnNext inF : List ℕ} {mX head cnt : ℕ}
    (hnode_lt : ∀ k < cnt, cnNode.getD (refGraftChainAt cnNext head k) 0 < inF.length)
    (hnode_inj : ∀ k₁ k₂, k₁ < cnt → k₂ < cnt →
      cnNode.getD (refGraftChainAt cnNext head k₁) 0 =
        cnNode.getD (refGraftChainAt cnNext head k₂) 0 → k₁ = k₂) :
    ∀ j ≤ cnt, ∀ s < inF.length,
      (refGraftMarkCNModel cnNode cnNext mX head j inF).getD s 0 =
        if h : ∃ k < j, cnNode.getD (refGraftChainAt cnNext head k) 0 = s then
          mX + refGraftChainAt cnNext head h.choose + 2
        else inF.getD s 0 := by
  intro j; induction j with
  | zero => intro _ s _; simp [refGraftMarkCNModel]
  | succ j ih =>
    intro hj s hs
    have hprev := ih (by wr_omega) s hs
    have hlen_j : (refGraftMarkCNModel cnNode cnNext mX head j inF).length = inF.length :=
      refGraftMarkCNModel_length ..
    dsimp only [refGraftMarkCNModel]
    wr_set ej := refGraftChainAt cnNext head j
    wr_set tj := cnNode.getD ej 0
    have htj_lt : tj < inF.length := hnode_lt j (by wr_omega)
    by_cases hst : s = tj
    · subst s
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_j]; exact htj_lt), List.getElem_set_self]
      have hex : ∃ k < j + 1, cnNode.getD (refGraftChainAt cnNext head k) 0 = tj := ⟨j, by wr_omega, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch_eq : hex.choose = j :=
        hnode_inj _ j (by have := hex.choose_spec.1; wr_omega) (by wr_omega) hex.choose_spec.2
      rw [hch_eq]
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_j]; exact hs),
        List.getElem_set_ne (Ne.symm hst), ← List.getD_eq_getElem _ _ (by rw [hlen_j]; exact hs), hprev]
      by_cases hex : ∃ k < j, cnNode.getD (refGraftChainAt cnNext head k) 0 = s
      · have hex' : ∃ k < j + 1, cnNode.getD (refGraftChainAt cnNext head k) 0 = s :=
          ⟨hex.choose, by have := hex.choose_spec.1; wr_omega, hex.choose_spec.2⟩
        simp only [hex, hex', ↓reduceDIte]
        have hch_eq : hex.choose = hex'.choose :=
          hnode_inj _ _ (by have := hex.choose_spec.1; wr_omega) (by have := hex'.choose_spec.1; wr_omega)
            (hex.choose_spec.2.trans hex'.choose_spec.2.symm)
        rw [hch_eq]
      · have hex' : ¬ ∃ k < j + 1, cnNode.getD (refGraftChainAt cnNext head k) 0 = s := by
          rintro ⟨k, hk, hkeq⟩
          by_cases hkj : k < j
          · exact hex ⟨k, hkj, hkeq⟩
          · have : k = j := by wr_omega
            subst this
            exact hst hkeq.symm
        simp only [hex, hex', ↓reduceDIte]

/-- Semantic summary of the Phase 2b-2 component-tree builder `refGraftBuildCompTreesModel`:
exact local-tree structure on `mX .. mX + nCN - 1` and blockage sentinels `S_base .. S_base + nBlk - 1`,
plus `RefGraftOneCompValid` for every `cid < numComps`, `inF` restoration, `unitRoot`, and `unitWeight`. -/
structure RefGraftPhase2bOut (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) (X : Finset ℕ) (n B cap nTot nBlk maxNodes mX S_base localCap : ℕ)
    (nid : V → ℕ) (blkL : List ℕ)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1) where
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  locBL : List ℕ
  locBag : List ℕ
  unitRoot : List ℕ
  unitWeight : List ℕ
  hpar_len : locPar.length = localCap
  hleft_len : locLeft.length = localCap
  hright_len : locRight.length = localCap
  hbl_len : locBL.length = localCap
  hbag_len : locBag.length = localCap * B
  hroot_len : unitRoot.length = p1.numComps
  hweight_len : unitWeight.length = p1.numComps
  hweight_eq : ∀ cid (hcid : cid < p1.numComps),
    unitWeight.getD cid 0 = refGraftUnitHeight G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1
  hroot_unb : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    let eHome := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) (cn.compCount.getD cid 0 - 1)
    unitRoot.getD cid 0 = mX + eHome ∧
    cn.cnNode.getD eHome 0 = nid (homeBag G VG AT.toRootedTD Tpref X C) ∧
    locPar.getD (mX + eHome) localCap = localCap
  hroot_blk : ∀ cid (hcid : cid < p1.numComps) (b : V),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b →
    ∀ bIdx < nBlk, blkL.getD bIdx 0 = nid b →
      unitRoot.getD cid 0 = S_base + bIdx ∧ locPar.getD (S_base + bIdx) localCap = localCap
  -- Exact bags and child/parent links for every component-tree node `mX + e` (`e < cn.nCN`):
  hnode_bag : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ k < cn.compCount.getD cid 0,
      let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
      ∀ t : V, cn.cnNode.getD e 0 = nid t →
        locBL.getD (mX + e) 0 = (compBag G VG AT.toRootedTD Tpref X C t).card ∧
        flatRow locBag B (mX + e) = encodeBagRow B (compBag G VG AT.toRootedTD Tpref X C t)
  hnode_children : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ k < cn.compCount.getD cid 0,
      let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
      ∀ t : V, cn.cnNode.getD e 0 = nid t →
        (locLeft.getD (mX + e) localCap < localCap → locRight.getD (mX + e) localCap < localCap →
          locLeft.getD (mX + e) localCap ≠ locRight.getD (mX + e) localCap) ∧
        (∀ chU < localCap,
          (chU = locLeft.getD (mX + e) localCap ∨ chU = locRight.getD (mX + e) localCap) ↔
          (∃ k' < cn.compCount.getD cid 0, ∃ ch : V,
            chU = mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k' ∧
            cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k') 0 = nid ch ∧
            AT.tree.parent ch = some t) ∨
          (∃ bIdx < nBlk, ∃ b : V,
            chU = S_base + bIdx ∧ blkL.getD bIdx 0 = nid b ∧
            b ∈ assocBlockages G VG AT.toRootedTD Tpref X C ∧ AT.tree.parent b = some t))
  hnode_par : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ k < cn.compCount.getD cid 0,
      let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
      ∀ t : V, cn.cnNode.getD e 0 = nid t →
        (t = homeBag G VG AT.toRootedTD Tpref X C → locPar.getD (mX + e) localCap = localCap) ∧
        (∀ p : V, AT.tree.parent t = some p → t ≠ homeBag G VG AT.toRootedTD Tpref X C →
          ∃ kp < cn.compCount.getD cid 0,
            cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) kp) 0 = nid p ∧
            locPar.getD (mX + e) localCap = mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) kp)
  hblk_par : ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
    (∃ cid, ∃ (hcid : cid < p1.numComps), ∃ C,
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C ∧
      b ∈ assocBlockages G VG AT.toRootedTD Tpref X C ∧
      ∃ kp < cn.compCount.getD cid 0, ∃ p : V,
        AT.tree.parent b = some p ∧
        cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) kp) 0 = nid p ∧
        locPar.getD (S_base + bIdx) localCap = mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) kp) ∨
    (∃ cid, ∃ (hcid : cid < p1.numComps),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b ∧
      locPar.getD (S_base + bIdx) localCap = localCap)
  hdx_untouched : ∀ u < mX,
    locPar.getD u localCap = localCap ∧ locLeft.getD u localCap = localCap ∧
    locRight.getD u localCap = localCap ∧ locBL.getD u 0 = 0 ∧
    flatRow locBag B u = List.replicate B 0
  hint_untouched : ∀ u, mX + cn.nCN ≤ u → u < S_base →
    locPar.getD u localCap = localCap ∧ locLeft.getD u localCap = localCap ∧
    locRight.getD u localCap = localCap ∧ locBL.getD u 0 = 0 ∧
    flatRow locBag B u = List.replicate B 0
  hblk_children_none : ∀ bIdx < nBlk,
    locLeft.getD (S_base + bIdx) localCap = localCap ∧
    locRight.getD (S_base + bIdx) localCap = localCap

/-- Helper: `refGraftAttachModel` attaches `child` to `par` when `par` currently has `< 2`
children, setting `parL[child] = par` and inserting `child` into `leftL[par]` (if empty) or
`rightL[par]` (otherwise), leaving all other entries untouched. -/
lemma refGraftAttachModel_getD {cap par child : ℕ} {parL leftL rightL : List ℕ}
    (hpL : parL.length = cap) (hlL : leftL.length = cap) (hrL : rightL.length = cap)
    (hpar : par < cap) (hch : child < cap) (hright_empty : rightL.getD par cap = cap) :
    let a := refGraftAttachModel cap par child parL leftL rightL
    a.1.length = cap ∧ a.2.1.length = cap ∧ a.2.2.length = cap ∧
    (∀ x < cap, a.1.getD x cap = if x = child then par else parL.getD x cap) ∧
    (∀ x < cap, x ≠ par → a.2.1.getD x cap = leftL.getD x cap ∧ a.2.2.getD x cap = rightL.getD x cap) ∧
    (leftL.getD par cap = cap → a.2.1.getD par cap = child ∧ a.2.2.getD par cap = cap) ∧
    (leftL.getD par cap < cap → a.2.1.getD par cap = leftL.getD par cap ∧ a.2.2.getD par cap = child) := by
  dsimp only [refGraftAttachModel]
  have h1 : ∀ x < cap, (parL.set child par).getD x cap = if x = child then par else parL.getD x cap := by
    intro x hx
    by_cases hxc : x = child
    · subst x; simp only [↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hch), List.getElem_set_self]
    · simp only [hxc, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hx),
        List.getElem_set_ne (Ne.symm hxc), ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hx)]
  by_cases hl : leftL.getD par cap = cap
  · rw [ite_eq_left_iff.mpr fun h => absurd hl h, ite_eq_left_iff.mpr fun h => absurd hl h]
    refine ⟨by rw [List.length_set, hpL], by rw [List.length_set, hlL], hrL, h1, ?_, fun _ => ?_, fun h => by wr_omega⟩
    · intro x hx hne
      exact ⟨by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlL]; exact hx),
          List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hlL]; exact hx)], rfl⟩
    · exact ⟨by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlL]; exact hpar), List.getElem_set_self],
        hright_empty⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hl, ite_eq_right_iff.mpr fun h => absurd h hl]
    refine ⟨by rw [List.length_set, hpL], hlL, by rw [List.length_set, hrL], h1, ?_, fun h => absurd h hl, fun _ => ?_⟩
    · intro x hx hne
      exact ⟨rfl, by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hrL]; exact hx),
        List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hrL]; exact hx)]⟩
    · exact ⟨rfl, by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hrL]; exact hpar), List.getElem_set_self]⟩

/-- Helper: `encodeBagRow` length and zero-padding properties. -/
lemma encodeBagRow_eq_of_props {B : ℕ} {row : List ℕ} {S : Finset ℕ}
    (_hlen : row.length = B) (_hcard : S.card ≤ B)
    (hpw : (row.take S.card).Pairwise (· < ·))
    (hmem : ∀ x, x ∈ row.take S.card ↔ x ∈ S)
    (hpad : row.drop S.card = List.replicate (B - S.card) 0) :
    row = encodeBagRow B S := by
  have htake : row.take S.card = S.sort (· ≤ ·) :=
    refGraft_eq_finset_sort_of_pairwise hpw hmem
  rw [← List.take_append_drop S.card row, htake, hpad]
  rfl

/-- Standalone semantic step for one call to `refGraftProcessChildModel` with opaque list
parameters, factored out to prevent `whnf` expansion of outer loop states. -/
lemma refGraft_processChild_step
    (cap mX S_base localCap B numV maxNodes ch cid es xLen0 : ℕ)
    (inF1 inBlk compId par0 left0 right0 xBagLen xBagBase xBag0' : List ℕ)
    (S0 XSub : Finset ℕ)
    (hes_max : es < maxNodes) (hes_u : mX + es < localCap)
    (hp0 : par0.length = localCap) (hl0 : left0.length = localCap) (hr0 : right0.length = localCap)
    (hxb0 : xBag0'.length = maxNodes * B)
    (hremp : right0.getD (mX + es) localCap = localCap)
    (hxlen0 : xLen0 ≤ B)
    (hpw0 : ((flatRow xBag0' B es).take xLen0).Pairwise (· < ·))
    (hpad0 : (flatRow xBag0' B es).drop xLen0 = List.replicate (B - xLen0) 0)
    (hmem0 : ∀ x, x ∈ (flatRow xBag0' B es).take xLen0 ↔ x ∈ S0)
    (hne0 : ∀ e' < maxNodes, e' ≠ es → flatRow xBag0' B e' = flatRow xBagBase B e')
    (hsub0 : S0 ⊆ XSub) (hXSub_le : XSub.card ≤ B)
    (hbranch1 : ch < cap → 1 < inF1.getD ch 0 →
      let chU := inF1.getD ch 0 - 2
      let chE := chU - mX
      chU < localCap ∧ chE < maxNodes ∧ chE ≠ es ∧ xBagLen.getD chE 0 ≤ B ∧
      ((flatRow xBagBase B chE).take (xBagLen.getD chE 0)).toFinset ⊆ XSub)
    (hbranch2 : ch < cap → ¬ 1 < inF1.getD ch 0 → 0 < inBlk.getD ch 0 →
      S_base + (inBlk.getD ch 0 - 1) < localCap) :
    let res := refGraftProcessChildModel cap mX S_base localCap B numV ch cid (mX + es) es xLen0
      inF1 inBlk compId par0 left0 right0 xBagLen xBag0'
    let S_ch : Finset ℕ :=
      if ch < cap ∧ 1 < inF1.getD ch 0 then
        let chE := (inF1.getD ch 0 - 2) - mX
        ((flatRow xBagBase B chE).take (xBagLen.getD chE 0)).toFinset
      else ∅
    let attCh : Option ℕ :=
      if ch < cap then
        if 1 < inF1.getD ch 0 then some (inF1.getD ch 0 - 2)
        else if 0 < inBlk.getD ch 0 ∧ compId.getD (numV + (inBlk.getD ch 0 - 1)) 0 = cid then
          some (S_base + (inBlk.getD ch 0 - 1))
        else none
      else none
    res.2.1.length = localCap ∧ res.2.2.1.length = localCap ∧ res.2.2.2.1.length = localCap ∧
    res.2.2.2.2.length = maxNodes * B ∧
    res.1 ≤ B ∧ ((flatRow res.2.2.2.2 B es).take res.1).Pairwise (· < ·) ∧
    (flatRow res.2.2.2.2 B es).drop res.1 = List.replicate (B - res.1) 0 ∧
    (∀ x, x ∈ (flatRow res.2.2.2.2 B es).take res.1 ↔ x ∈ S0 ∪ S_ch) ∧
    (∀ e' < maxNodes, e' ≠ es → flatRow res.2.2.2.2 B e' = flatRow xBagBase B e') ∧
    (S0 ∪ S_ch ⊆ XSub) ∧
    (match attCh with
     | none =>
       res.2.1 = par0 ∧ res.2.2.1 = left0 ∧ res.2.2.2.1 = right0
     | some chU =>
       chU < localCap ∧
       (∀ u < localCap, res.2.1.getD u localCap = if u = chU then mX + es else par0.getD u localCap) ∧
       (∀ u < localCap, u ≠ mX + es →
         res.2.2.1.getD u localCap = left0.getD u localCap ∧
         res.2.2.2.1.getD u localCap = right0.getD u localCap) ∧
       (left0.getD (mX + es) localCap = localCap →
         res.2.2.1.getD (mX + es) localCap = chU ∧ res.2.2.2.1.getD (mX + es) localCap = localCap) ∧
       (left0.getD (mX + es) localCap < localCap →
         res.2.2.1.getD (mX + es) localCap = left0.getD (mX + es) localCap ∧
         res.2.2.2.1.getD (mX + es) localCap = chU)) := by
  dsimp only [refGraftProcessChildModel]
  by_cases hch_cap : ch < cap
  · simp only [hch_cap, true_and, ↓reduceIte]
    by_cases hgt1 : 1 < inF1.getD ch 0
    · simp only [hgt1, ↓reduceIte]
      obtain ⟨hchU_lt, hchE_max, hchE_ne, hchLen_le, hsub_ch⟩ := hbranch1 hch_cap hgt1
      have hS_sub : S0 ∪ ((flatRow xBagBase B ((inF1.getD ch 0 - 2) - mX)).take
          (xBagLen.getD ((inF1.getD ch 0 - 2) - mX) 0)).toFinset ⊆ XSub :=
        Finset.union_subset hsub0 hsub_ch
      have hrow_ch : flatRow xBag0' B ((inF1.getD ch 0 - 2) - mX) =
          flatRow xBagBase B ((inF1.getD ch 0 - 2) - mX) :=
        hne0 _ hchE_max hchE_ne
      have hcard_mg : (((flatRow xBag0' B es).take xLen0).toFinset ∪
            ((flatRow xBag0' B ((inF1.getD ch 0 - 2) - mX)).take
              (xBagLen.getD ((inF1.getD ch 0 - 2) - mX) 0)).toFinset).card ≤ B := by
        have hS0_eq : ((flatRow xBag0' B es).take xLen0).toFinset = S0 := by
          ext v; rw [List.mem_toFinset, hmem0]
        rw [hS0_eq, hrow_ch]
        exact le_trans (Finset.card_le_card hS_sub) hXSub_le
      have hmg := refGraftMergeRowModel_props (flatRow xBag0' B ((inF1.getD ch 0 - 2) - mX))
        (xBagLen.getD ((inF1.getD ch 0 - 2) - mX) 0) xLen0 B (flatRow xBag0' B es)
        (by rw [flatRow_length hxb0 hchE_max]; exact hchLen_le)
        (flatRow_length hxb0 hes_max) hxlen0 hpw0 hpad0 hcard_mg
        (xBagLen.getD ((inF1.getD ch 0 - 2) - mX) 0) le_rfl
      have hatt := refGraftAttachModel_getD hp0 hl0 hr0 hes_u hchU_lt hremp
      refine ⟨hatt.1, hatt.2.1, hatt.2.2.1, flatSetRow_length hxb0 hmg.1 hes_max,
        hmg.2.1, ?_, ?_, ?_, ?_, hS_sub, hchU_lt, hatt.2.2.2.1, hatt.2.2.2.2.1, hatt.2.2.2.2.2.1, hatt.2.2.2.2.2.2⟩
      · rw [flatRow_flatSetRow_self hxb0 hmg.1 hes_max]; exact hmg.2.2.1
      · rw [flatRow_flatSetRow_self hxb0 hmg.1 hes_max]; exact hmg.2.2.2.1
      · intro x
        rw [flatRow_flatSetRow_self hxb0 hmg.1 hes_max, hmg.2.2.2.2.1 x, hmem0 x, hrow_ch]
        simp only [Finset.mem_union, List.mem_toFinset]
      · intro e' he' hne'
        rw [flatRow_flatSetRow_ne hxb0 hmg.1 hes_max he' hne']
        exact hne0 e' he' hne'
    · simp only [hgt1, ↓reduceIte, Finset.union_empty]
      by_cases hblk_pos : 0 < inBlk.getD ch 0
      · simp only [hblk_pos, true_and, ↓reduceIte]
        have hchU_lt := hbranch2 hch_cap hgt1 hblk_pos
        by_cases hcid_b : compId.getD (numV + (inBlk.getD ch 0 - 1)) 0 = cid
        · simp only [hcid_b, ↓reduceIte]
          have hatt := refGraftAttachModel_getD hp0 hl0 hr0 hes_u hchU_lt hremp
          exact ⟨hatt.1, hatt.2.1, hatt.2.2.1, hxb0, hxlen0, hpw0, hpad0, hmem0, hne0, hsub0,
            hchU_lt, hatt.2.2.2.1, hatt.2.2.2.2.1, hatt.2.2.2.2.2.1, hatt.2.2.2.2.2.2⟩
        · simp only [hcid_b, ↓reduceIte]
          exact ⟨hp0, hl0, hr0, hxb0, hxlen0, hpw0, hpad0, hmem0, hne0, hsub0, trivial, trivial, trivial⟩
      · simp only [hblk_pos, false_and, ↓reduceIte]
        exact ⟨hp0, hl0, hr0, hxb0, hxlen0, hpw0, hpad0, hmem0, hne0, hsub0, trivial, trivial, trivial⟩
  · simp only [hch_cap, false_and, ↓reduceIte, Finset.union_empty]
    exact ⟨hp0, hl0, hr0, hxb0, hxlen0, hpw0, hpad0, hmem0, hne0, hsub0, trivial, trivial, trivial⟩

/-- Standalone semantic step for building a component node's final sorted bag row (`m1` + `m2`)
from its `xBag` row and original `bagRow`, with opaque list parameters to avoid `whnf` expansion. -/
lemma refGraft_buildNodeBag_step
    (B bLen cid xLen : ℕ) (xBagRow bagRow locBag0 inXL mapV compId : List ℕ)
    (XSub CSub Target : Finset ℕ)
    (hxBag_len : xBagRow.length = B) (hxLen_le : xLen ≤ B)
    (hloc0 : locBag0 = List.replicate B 0)
    (hxMem : ∀ x, x ∈ xBagRow.take xLen ↔ x ∈ XSub)
    (hfilt : refGraftFilterCompSet bagRow inXL mapV compId bLen cid = CSub)
    (hTarget : Target = CSub ∪ XSub)
    (hXSub_le : XSub.card ≤ B) (hTarget_le : Target.card ≤ B) :
    let m1 := refGraftMergeRowModel xBagRow xLen 0 locBag0
    let m2 := refGraftFilterCompRowModel bagRow inXL mapV compId cid bLen m1.1 m1.2
    m2.2.length = B ∧ m2.1 = Target.card ∧ m2.2 = encodeBagRow B Target := by
  have hm1 := refGraftMergeRowModel_props xBagRow xLen 0 B locBag0
    (by rw [hxBag_len]; exact hxLen_le)
    (by rw [hloc0, List.length_replicate]) (Nat.zero_le B) (by simp)
    (by rw [hloc0]; simp)
    (by
      have hto : (xBagRow.take xLen).toFinset = XSub := by
        ext v; rw [List.mem_toFinset, hxMem]
      simp [hto]; exact hXSub_le) xLen le_rfl
  wr_set m1 := refGraftMergeRowModel xBagRow xLen 0 locBag0
  have hm2 := refGraftFilterCompRowModel_props bagRow inXL mapV compId bLen cid m1.1 B m1.2
    hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2.1
    (by
      have hto : (m1.2.take m1.1).toFinset = XSub := by
        ext v; rw [List.mem_toFinset, hm1.2.2.2.2.1 v]; simp [hxMem]
      rw [hto, hfilt, Finset.union_comm, ← hTarget]
      exact hTarget_le) bLen le_rfl
  wr_set m2 := refGraftFilterCompRowModel bagRow inXL mapV compId cid bLen m1.1 m1.2
  have hm2_mem : ∀ x, x ∈ m2.2.take m2.1 ↔ x ∈ Target := by
    intro x
    rw [hm2.2.2.2.2.1 x, hm1.2.2.2.2.1 x, hfilt, hTarget]
    simp only [List.take_zero, List.not_mem_nil, false_or, hxMem, Finset.mem_union, or_comm]
  have hm2_card : m2.1 = Target.card := by
    have h1 := refGraft_eq_finset_sort_of_pairwise hm2.2.2.1 hm2_mem
    have h2 := congrArg List.length h1
    rw [List.length_take, hm2.1, Nat.min_eq_left hm2.2.1, Finset.length_sort] at h2
    exact h2
  refine ⟨hm2.1, hm2_card, encodeBagRow_eq_of_props hm2.1 hTarget_le
    (hm2_card ▸ hm2.2.2.1) (hm2_card ▸ hm2_mem) (hm2_card ▸ hm2.2.2.2.1)⟩

/-- Standalone 4-case helper combining two sequential child-attachment specs (`attL`, `attR`)
for a fresh node `uNode` whose left and right child slots start empty (`localCap`). -/
lemma refGraft_twoChild_attach
    {localCap uNode : ℕ}
    {par0 left0 right0 par1 left1 right1 par2 left2 right2 : List ℕ}
    {attL attR : Option ℕ}
    (hlemp0 : left0.getD uNode localCap = localCap)
    (hremp0 : right0.getD uNode localCap = localCap)
    (hatt1 : match attL with
      | none => par1 = par0 ∧ left1 = left0 ∧ right1 = right0
      | some chU =>
        chU < localCap ∧
        (∀ u < localCap, par1.getD u localCap = if u = chU then uNode else par0.getD u localCap) ∧
        (∀ u < localCap, u ≠ uNode → left1.getD u localCap = left0.getD u localCap ∧ right1.getD u localCap = right0.getD u localCap) ∧
        (left0.getD uNode localCap = localCap → left1.getD uNode localCap = chU ∧ right1.getD uNode localCap = localCap) ∧
        (left0.getD uNode localCap < localCap → left1.getD uNode localCap = left0.getD uNode localCap ∧ right1.getD uNode localCap = chU))
    (hatt2 : match attR with
      | none => par2 = par1 ∧ left2 = left1 ∧ right2 = right1
      | some chU =>
        chU < localCap ∧
        (∀ u < localCap, par2.getD u localCap = if u = chU then uNode else par1.getD u localCap) ∧
        (∀ u < localCap, u ≠ uNode → left2.getD u localCap = left1.getD u localCap ∧ right2.getD u localCap = right1.getD u localCap) ∧
        (left1.getD uNode localCap = localCap → left2.getD uNode localCap = chU ∧ right2.getD uNode localCap = localCap) ∧
        (left1.getD uNode localCap < localCap → left2.getD uNode localCap = left1.getD uNode localCap ∧ right2.getD uNode localCap = chU))
    (hdisj : ∀ u1 u2, attL = some u1 → attR = some u2 → u1 ≠ u2) :
    (left2.getD uNode localCap < localCap → right2.getD uNode localCap < localCap →
      left2.getD uNode localCap ≠ right2.getD uNode localCap) ∧
    (∀ chU < localCap,
      (chU = left2.getD uNode localCap ∨ chU = right2.getD uNode localCap) ↔
      attL = some chU ∨ attR = some chU) ∧
    (∀ u < localCap, u ≠ uNode →
      left2.getD u localCap = left0.getD u localCap ∧
      right2.getD u localCap = right0.getD u localCap) ∧
    (∀ u < localCap,
      par2.getD u localCap =
        if attL = some u ∨ attR = some u then uNode else par0.getD u localCap) := by
  cases attL with
  | none =>
    cases attR with
    | none =>
      rw [hatt2.1, hatt2.2.1, hatt2.2.2, hatt1.1, hatt1.2.1, hatt1.2.2]
      refine ⟨fun h => by wr_omega, fun chU hchU => ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun u _ => by simp⟩
      rw [hlemp0, hremp0]; constructor <;> intro h
      · wr_omega
      · rcases h with h | h <;> cases h
    | some uR =>
      rw [hatt1.1, hatt1.2.1, hatt1.2.2] at hatt2
      have ⟨hlR, hrR⟩ := hatt2.2.2.2.1 hlemp0
      refine ⟨fun _ h => by wr_omega, fun chU hchU => ?_, hatt2.2.2.1, fun u hu => ?_⟩
      · rw [hlR, hrR]; constructor
        · rintro (rfl | h); exact Or.inr rfl; wr_omega
        · rintro (h | h); cases h; exact Or.inl (Option.some.inj h).symm
      · rw [hatt2.2.1 u hu]; simp only [reduceCtorEq, Option.some.injEq, false_or, eq_comm]
  | some uL =>
    have ⟨hlL, hrL⟩ := hatt1.2.2.2.1 hlemp0
    cases attR with
    | none =>
      rw [hatt2.1, hatt2.2.1, hatt2.2.2]
      refine ⟨fun _ h => by wr_omega, fun chU hchU => ?_, hatt1.2.2.1, fun u hu => ?_⟩
      · rw [hlL, hrL]; constructor
        · rintro (rfl | h); exact Or.inl rfl; wr_omega
        · rintro (h | h); exact Or.inl (Option.some.inj h).symm; cases h
      · rw [hatt1.2.1 u hu]; simp only [reduceCtorEq, Option.some.injEq, or_false, eq_comm]
    | some uR =>
      have ⟨hlR, hrR⟩ := hatt2.2.2.2.2 (by rw [hlL]; exact hatt1.1)
      rw [hlL] at hlR
      refine ⟨fun _ _ => by rw [hlR, hrR]; exact hdisj uL uR rfl rfl,
        fun chU hchU => ?_,
        fun u hu hne => ⟨(hatt2.2.2.1 u hu hne).1.trans (hatt1.2.2.1 u hu hne).1,
          (hatt2.2.2.1 u hu hne).2.trans (hatt1.2.2.1 u hu hne).2⟩,
        fun u hu => ?_⟩
      · rw [hlR, hrR]; simp only [Option.some.injEq, eq_comm]
      · rw [hatt2.2.1 u hu, hatt1.2.1 u hu]
        by_cases huR : u = uR
        · subst huR; simp
        · by_cases huL : u = uL
          · subst huL; simp [huR]
          · simp [huR, huL, Ne.symm huR, Ne.symm huL]

/-- Standalone single-node evaluation of `refGraftBuildOneNodeModel` with opaque input state `st`,
returning exact lengths, untouched-entry preservation, updated `xBag`/`locBag` rows, and exact
child/parent attachments for `(mX + es)`. Factored out so `refGraft_buildUnbOne_spec` never
unfolds the nested `r0 → xBag0 → r1 → r2 → m1 → m2` chain during its induction. -/
lemma refGraft_buildOneNode_eval
    (cap mX S_base localCap B numV maxNodes es cid t : ℕ)
    (cnNode leftL rightL blL bagFlat inXL inF1 inBlk mapV compId ifaceLen ifaceFlat : List ℕ)
    (st : RefGraftLocState)
    (InterSet CSub XSub Target : Finset ℕ)
    (ht_eq : cnNode.getD es 0 = t)
    (hes_max : es < maxNodes) (hes_u : mX + es < localCap)
    (hs1 : st.1.length = localCap) (hs2 : st.2.1.length = localCap) (hs3 : st.2.2.1.length = localCap)
    (hs4 : st.2.2.2.1.length = localCap) (hs5 : st.2.2.2.2.1.length = localCap * B)
    (hs6 : st.2.2.2.2.2.1.length = maxNodes) (hs7 : st.2.2.2.2.2.2.length = maxNodes * B)
    (hlemp0 : st.2.1.getD (mX + es) localCap = localCap)
    (hremp0 : st.2.2.1.getD (mX + es) localCap = localCap)
    (hbag0 : flatRow st.2.2.2.2.1 B (mX + es) = List.replicate B 0)
    (hxbag0 : flatRow st.2.2.2.2.2.2 B es = List.replicate B 0)
    (hbLen_le : blL.getD t 0 ≤ (flatRow bagFlat B t).length)
    (hinter_eq : refGraftInterSet (flatRow bagFlat B t) (flatRow ifaceFlat B cid)
      (blL.getD t 0) (ifaceLen.getD cid 0) = InterSet)
    (hinter_card : InterSet.card ≤ B) (hinter_sub : InterSet ⊆ XSub)
    (hfilt_eq : refGraftFilterCompSet (flatRow bagFlat B t) inXL mapV compId (blL.getD t 0) cid = CSub)
    (hXSub_eq :
      (InterSet ∪
        (if leftL.getD t cap < cap ∧ 1 < inF1.getD (leftL.getD t cap) 0 then
           let chE := (inF1.getD (leftL.getD t cap) 0 - 2) - mX
           ((flatRow st.2.2.2.2.2.2 B chE).take (st.2.2.2.2.2.1.getD chE 0)).toFinset
         else ∅)) ∪
        (if rightL.getD t cap < cap ∧ 1 < inF1.getD (rightL.getD t cap) 0 then
           let chE := (inF1.getD (rightL.getD t cap) 0 - 2) - mX
           ((flatRow st.2.2.2.2.2.2 B chE).take (st.2.2.2.2.2.1.getD chE 0)).toFinset
         else ∅) = XSub)
    (hTarget : Target = CSub ∪ XSub)
    (hXSub_le : XSub.card ≤ B) (hTarget_le : Target.card ≤ B)
    (hbr1 : ∀ ch, ch = leftL.getD t cap ∨ ch = rightL.getD t cap →
      ch < cap → 1 < inF1.getD ch 0 →
      let chU := inF1.getD ch 0 - 2
      let chE := chU - mX
      chU < localCap ∧ chE < maxNodes ∧ chE ≠ es ∧ st.2.2.2.2.2.1.getD chE 0 ≤ B ∧
      ((flatRow st.2.2.2.2.2.2 B chE).take (st.2.2.2.2.2.1.getD chE 0)).toFinset ⊆ XSub)
    (hbr2 : ∀ ch, ch = leftL.getD t cap ∨ ch = rightL.getD t cap →
      ch < cap → ¬ 1 < inF1.getD ch 0 → 0 < inBlk.getD ch 0 →
      S_base + (inBlk.getD ch 0 - 1) < localCap)
    (hLR_disj : ∀ u1 u2,
      (if leftL.getD t cap < cap then
        if 1 < inF1.getD (leftL.getD t cap) 0 then some (inF1.getD (leftL.getD t cap) 0 - 2)
        else if 0 < inBlk.getD (leftL.getD t cap) 0 ∧ compId.getD (numV + (inBlk.getD (leftL.getD t cap) 0 - 1)) 0 = cid then
          some (S_base + (inBlk.getD (leftL.getD t cap) 0 - 1))
        else none
       else none) = some u1 →
      (if rightL.getD t cap < cap then
        if 1 < inF1.getD (rightL.getD t cap) 0 then some (inF1.getD (rightL.getD t cap) 0 - 2)
        else if 0 < inBlk.getD (rightL.getD t cap) 0 ∧ compId.getD (numV + (inBlk.getD (rightL.getD t cap) 0 - 1)) 0 = cid then
          some (S_base + (inBlk.getD (rightL.getD t cap) 0 - 1))
        else none
       else none) = some u2 → u1 ≠ u2) :
    let chOpt : ℕ → Option ℕ := fun ch =>
      if ch < cap then
        if 1 < inF1.getD ch 0 then some (inF1.getD ch 0 - 2)
        else if 0 < inBlk.getD ch 0 ∧ compId.getD (numV + (inBlk.getD ch 0 - 1)) 0 = cid then
          some (S_base + (inBlk.getD ch 0 - 1))
        else none
      else none
    let ns := refGraftBuildOneNodeModel cap mX S_base localCap B numV es cid
      cnNode leftL rightL blL bagFlat inXL inF1 inBlk mapV compId ifaceLen ifaceFlat st
    ns.1.length = localCap ∧ ns.2.1.length = localCap ∧ ns.2.2.1.length = localCap ∧
    ns.2.2.2.1.length = localCap ∧ ns.2.2.2.2.1.length = localCap * B ∧
    ns.2.2.2.2.2.1.length = maxNodes ∧ ns.2.2.2.2.2.2.length = maxNodes * B ∧
    -- Untouched outside es / mX+es:
    (∀ u < localCap, u ≠ mX + es →
      ns.2.1.getD u localCap = st.2.1.getD u localCap ∧
      ns.2.2.1.getD u localCap = st.2.2.1.getD u localCap ∧
      ns.2.2.2.1.getD u 0 = st.2.2.2.1.getD u 0 ∧
      flatRow ns.2.2.2.2.1 B u = flatRow st.2.2.2.2.1 B u) ∧
    (∀ e' < maxNodes, e' ≠ es →
      ns.2.2.2.2.2.1.getD e' 0 = st.2.2.2.2.2.1.getD e' 0 ∧
      flatRow ns.2.2.2.2.2.2 B e' = flatRow st.2.2.2.2.2.2 B e') ∧
    -- Parent array update:
    (∀ u < localCap,
      ns.1.getD u localCap =
        if chOpt (leftL.getD t cap) = some u ∨ chOpt (rightL.getD t cap) = some u then
          mX + es
        else st.1.getD u localCap) ∧
    -- Updated node es / mX+es:
    ns.2.2.2.2.2.1.getD es 0 = XSub.card ∧
    flatRow ns.2.2.2.2.2.2 B es = encodeBagRow B XSub ∧
    ns.2.2.2.1.getD (mX + es) 0 = Target.card ∧
    flatRow ns.2.2.2.2.1 B (mX + es) = encodeBagRow B Target ∧
    (ns.2.1.getD (mX + es) localCap < localCap → ns.2.2.1.getD (mX + es) localCap < localCap →
      ns.2.1.getD (mX + es) localCap ≠ ns.2.2.1.getD (mX + es) localCap) ∧
    (∀ chU < localCap,
      (chU = ns.2.1.getD (mX + es) localCap ∨ chU = ns.2.2.1.getD (mX + es) localCap) ↔
      chOpt (leftL.getD t cap) = some chU ∨ chOpt (rightL.getD t cap) = some chU) := by
  dsimp only [refGraftBuildOneNodeModel]
  rw [ht_eq]
  let bagRow := flatRow bagFlat B t
  let ifaceRow := flatRow ifaceFlat B cid
  let bLen := blL.getD t 0
  let iLen := ifaceLen.getD cid 0
  let r0 := refGraftInterRowModel bagRow ifaceRow iLen bLen 0 (flatRow st.2.2.2.2.2.2 B es)
  let xBag0 := flatSetRow st.2.2.2.2.2.2 B es r0.2
  let r1 := refGraftProcessChildModel cap mX S_base localCap B numV (leftL.getD t cap) cid (mX + es) es r0.1
    inF1 inBlk compId st.1 st.2.1 st.2.2.1 st.2.2.2.2.2.1 xBag0
  let r2 := refGraftProcessChildModel cap mX S_base localCap B numV (rightL.getD t cap) cid (mX + es) es r1.1
    inF1 inBlk compId r1.2.1 r1.2.2.1 r1.2.2.2.1 st.2.2.2.2.2.1 r1.2.2.2.2
  let xBagLen' := st.2.2.2.2.2.1.set es r2.1
  let xBag' := r2.2.2.2.2
  let m1 := refGraftMergeRowModel (flatRow xBag' B es) r2.1 0 (flatRow st.2.2.2.2.1 B (mX + es))
  let m2 := refGraftFilterCompRowModel bagRow inXL mapV compId cid bLen m1.1 m1.2
  let locBL' := st.2.2.2.1.set (mX + es) m2.1
  let locBag' := flatSetRow st.2.2.2.2.1 B (mX + es) m2.2
  have hr0_pr := refGraftInterRowModel_props bagRow ifaceRow bLen iLen 0 B (flatRow st.2.2.2.2.2.2 B es)
    hbLen_le (by rw [hxbag0, List.length_replicate]) (Nat.zero_le B) (by simp)
    (by rw [hxbag0]; simp) (by simp; rw [hinter_eq]; exact hinter_card) bLen le_rfl
  have hxBag0_len : xBag0.length = maxNodes * B := flatSetRow_length hs7 hr0_pr.1 hes_max
  have hxBag0_row_es : flatRow xBag0 B es = r0.2 := flatRow_flatSetRow_self hs7 hr0_pr.1 hes_max
  have hxBag0_row_ne : ∀ e' < maxNodes, e' ≠ es → flatRow xBag0 B e' = flatRow st.2.2.2.2.2.2 B e' :=
    fun e' he' hne => flatRow_flatSetRow_ne hs7 hr0_pr.1 hes_max he' hne
  have hr1_pr := refGraft_processChild_step cap mX S_base localCap B numV maxNodes
    (leftL.getD t cap) cid es r0.1 inF1 inBlk compId st.1 st.2.1 st.2.2.1
    st.2.2.2.2.2.1 st.2.2.2.2.2.2 xBag0 InterSet XSub
    hes_max hes_u hs1 hs2 hs3 hxBag0_len hremp0 hr0_pr.2.1
    (by rw [hxBag0_row_es]; exact hr0_pr.2.2.1)
    (by rw [hxBag0_row_es]; exact hr0_pr.2.2.2.1)
    (fun x => by rw [hxBag0_row_es, hr0_pr.2.2.2.2.1 x, hinter_eq]; simp)
    hxBag0_row_ne hinter_sub hXSub_le (hbr1 _ (Or.inl rfl)) (hbr2 _ (Or.inl rfl))
  have hr1_remp : r1.2.2.2.1.getD (mX + es) localCap = localCap := by
    have hatt1 := hr1_pr.2.2.2.2.2.2.2.2.2.2
    split_ifs at hatt1
    · exact (hatt1.2.2.2.1 hlemp0).2
    · exact (hatt1.2.2.2.1 hlemp0).2
    · rw [hatt1.2.2]; exact hremp0
    · rw [hatt1.2.2]; exact hremp0
  have hr2_pr := refGraft_processChild_step cap mX S_base localCap B numV maxNodes
    (rightL.getD t cap) cid es r1.1 inF1 inBlk compId r1.2.1 r1.2.2.1 r1.2.2.2.1
    st.2.2.2.2.2.1 st.2.2.2.2.2.2 r1.2.2.2.2 _ XSub
    hes_max hes_u hr1_pr.1 hr1_pr.2.1 hr1_pr.2.2.1 hr1_pr.2.2.2.1 hr1_remp hr1_pr.2.2.2.2.1
    hr1_pr.2.2.2.2.2.1 hr1_pr.2.2.2.2.2.2.1 hr1_pr.2.2.2.2.2.2.2.1 hr1_pr.2.2.2.2.2.2.2.2.1
    hr1_pr.2.2.2.2.2.2.2.2.2.1 hXSub_le (hbr1 _ (Or.inr rfl)) (hbr2 _ (Or.inr rfl))
  have hSr2_eq : ∀ x, x ∈ (flatRow xBag' B es).take r2.1 ↔ x ∈ XSub := by
    intro x; rw [hr2_pr.2.2.2.2.2.2.2.1 x, hXSub_eq]
  have hr2_card : r2.1 = XSub.card := by
    have h1 := refGraft_eq_finset_sort_of_pairwise hr2_pr.2.2.2.2.2.1 hSr2_eq
    have h2 := congrArg List.length h1
    rw [List.length_take, flatRow_length hr2_pr.2.2.2.1 hes_max, Nat.min_eq_left hr2_pr.2.2.2.2.1,
      Finset.length_sort] at h2
    exact h2
  have hxBag'_es : flatRow xBag' B es = encodeBagRow B XSub :=
    encodeBagRow_eq_of_props (flatRow_length hr2_pr.2.2.2.1 hes_max) hXSub_le
      (hr2_card ▸ hr2_pr.2.2.2.2.2.1) (hr2_card ▸ hSr2_eq) (hr2_card ▸ hr2_pr.2.2.2.2.2.2.1)
  have hnb := refGraft_buildNodeBag_step B bLen cid r2.1
    (flatRow xBag' B es) bagRow (flatRow st.2.2.2.2.1 B (mX + es)) inXL mapV compId
    XSub CSub Target (flatRow_length hr2_pr.2.2.2.1 hes_max) hr2_pr.2.2.2.2.1 hbag0
    hSr2_eq hfilt_eq hTarget hXSub_le hTarget_le
  have hch := refGraft_twoChild_attach hlemp0 hremp0
    hr1_pr.2.2.2.2.2.2.2.2.2.2 hr2_pr.2.2.2.2.2.2.2.2.2.2 hLR_disj
  refine ⟨hr2_pr.1, hr2_pr.2.1, hr2_pr.2.2.1, by rw [List.length_set, hs4],
    flatSetRow_length hs5 hnb.1 hes_u, by rw [List.length_set, hs6], hr2_pr.2.2.2.1,
    ?_, ?_, hch.2.2.2, ?_, hxBag'_es, ?_, ?_, hch.1, hch.2.1⟩
  · intro u hu hne
    refine ⟨(hch.2.2.1 u hu hne).1, (hch.2.2.1 u hu hne).2, ?_, flatRow_flatSetRow_ne hs5 hnb.1 hes_u hu hne⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hs4]; exact hu),
      List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hs4]; exact hu)]
  · intro e' he' hne
    refine ⟨?_, hr2_pr.2.2.2.2.2.2.2.2.1 e' he' hne⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hs6]; exact he'),
      List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hs6]; exact he')]
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hs6]; exact hes_max), List.getElem_set_self]
    exact hr2_card
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hs4]; exact hes_u), List.getElem_set_self]
    exact hnb.2.1
  · rw [flatRow_flatSetRow_self hs5 hnb.1 hes_u]; exact hnb.2.2

end RefGraftBuildCompTreesBridge

end MinorDecomp.Dyn
