module

public import MinorDecomp.Dyn.WramRefineGraftBridge2a
public import MinorDecomp.Dyn.WramRefineGraftComp2c

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b-1 Pure Semantic Bridge: Component-Node Collection (`WramRefineGraftBridge2b`)

Bridges the Phase 2b-1 pure WRAM model `refGraftCollectCNModel` to the combinatorial component
trees of `RefineSteps` and `WramRefineGraftPot`. Proves `refGraft_collectCN_spec`, showing that
`refGraftCollectCNModel` partitions `0 .. nCN - 1` across unblocked components `cid`, with each
chain `compHead[cid]` listing `{t ∈ F | (C ∩ D.bag t).Nonempty}` in strictly decreasing
`expOrd` order (bottom-up: children before parents, ending at `homeBag C`), while
isolated-blockage components have `compCount[cid] = 0`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Phase 2b-1 — Component-Node Collection (`refGraftCollectCNModel`) -/

section RefGraftCollectCNBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Semantic summary of the Phase 2b-1 component-node collector `refGraftCollectCNModel`. -/
structure RefGraftCNOut (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) (X : Finset ℕ) (n B cap nTot nBlk maxNodes : ℕ) (nid : V → ℕ)
    (blkL : List ℕ) (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL) where
  nCN : ℕ
  compHead : List ℕ
  compCount : List ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  expIdxOf : ℕ → ℕ
  ownerCid : ℕ → ℕ
  hnCN_le : nCN ≤ nTot * B
  hhead_len : compHead.length = p1.numComps
  hcnt_len : compCount.length = p1.numComps
  hnode_len : cnNode.length = maxNodes
  hnext_len : cnNext.length = maxNodes
  hsum_cnt : ∑ cid ∈ Finset.range p1.numComps, compCount.getD cid 0 = nCN
  hchain_lt : ∀ cid < p1.numComps, ∀ k < compCount.getD cid 0,
    refGraftChainAt cnNext (compHead.getD cid 0) k < nCN
  hchain_owner : ∀ cid < p1.numComps, ∀ k < compCount.getD cid 0,
    ownerCid (refGraftChainAt cnNext (compHead.getD cid 0) k) = cid
  hchain_expIdx_lt : ∀ e < nCN, expIdxOf e < nTot ∧ cnNode.getD e 0 = p1.expOrd.getD (expIdxOf e) 0
  hchain_strictDec : ∀ cid < p1.numComps, ∀ k₁ k₂, k₁ < k₂ → k₂ < compCount.getD cid 0 →
    expIdxOf (refGraftChainAt cnNext (compHead.getD cid 0) k₂) <
      expIdxOf (refGraftChainAt cnNext (compHead.getD cid 0) k₁)
  hunb_chain_iff : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ t : V,
      (∃ k < compCount.getD cid 0, cnNode.getD (refGraftChainAt cnNext (compHead.getD cid 0) k) 0 = nid t) ↔
      t ∈ exploration G VG AT.toRootedTD Tpref X ∧ (C ∩ AT.bag t).Nonempty
  hunb_pos : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    0 < compCount.getD cid 0
  hunb_last_home : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    cnNode.getD (refGraftChainAt cnNext (compHead.getD cid 0) (compCount.getD cid 0 - 1)) 0 =
      nid (homeBag G VG AT.toRootedTD Tpref X C)
  hblk_zero : ∀ cid (hcid : cid < p1.numComps) (b : V),
    (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b →
    compCount.getD cid 0 = 0
  howner_in_chain : ∀ e < nCN,
    ownerCid e < p1.numComps ∧
    ∃ k < compCount.getD (ownerCid e) 0, refGraftChainAt cnNext (compHead.getD (ownerCid e) 0) k = e

/-- Helper: `refGraftChainAt` is invariant when `cnNext` is modified only at indices `≥ n0`
and all chain elements lie `< n0`. -/
lemma refGraftChainAt_set_ge {cnNext : List ℕ} {head e val n0 : ℕ}
    (hge : n0 ≤ e) :
    ∀ k, (∀ j < k, refGraftChainAt cnNext head j < n0) →
      refGraftChainAt (cnNext.set e val) head k = refGraftChainAt cnNext head k := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hlt
    have hk_lt : refGraftChainAt cnNext head k < n0 := hlt k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
    simp only [refGraftChainAt, hprev]
    by_cases hlen : refGraftChainAt cnNext head k < cnNext.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlen),
        List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ hlen]
    · rw [List.getD_eq_default _ _ (by rw [List.length_set]; wr_omega),
        List.getD_eq_default _ _ (by wr_omega)]

/-- Helper: pushing a fresh entry `e = n0` at head of a chain with `cnNext[e] := oldH`
prepends `e` to the chain and shifts all previous positions by `+ 1`. -/
lemma refGraftChainAt_push {cnNext : List ℕ} {e oldH : ℕ}
    (he : e < cnNext.length) :
    ∀ k, (∀ j < k, refGraftChainAt cnNext oldH j < e) →
      refGraftChainAt (cnNext.set e oldH) e (k + 1) = refGraftChainAt cnNext oldH k := by
  intro k; induction k with
  | zero =>
    intro _
    simp only [refGraftChainAt]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact he), List.getElem_set_self]
  | succ k ih =>
    intro hlt
    have hk_lt : refGraftChainAt cnNext oldH k < e := hlt k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
    change (cnNext.set e oldH).getD (refGraftChainAt (cnNext.set e oldH) e (k + 1)) 0 =
      cnNext.getD (refGraftChainAt cnNext oldH k) 0
    rw [hprev]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega),
      List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]

/-- Single-bag invariant for `refGraftCollectCNBagModel` at exploration index `i` (`t = expOrd[i]`). -/
lemma refGraft_collectCNBag_inv
    {numComps maxNodes t : ℕ}
    {bagRow inXL mapV compId : List ℕ} {bLen : ℕ}
    (hvOk : ∀ j < bLen, inXL.getD (bagRow.getD j 0) 0 = 0 →
      compId.getD (mapV.getD (bagRow.getD j 0) 0 - 1) 0 < numComps)
    (st : RefGraftCNState)
    (hhL : st.2.1.length = numComps) (hcL : st.2.2.1.length = numComps)
    (hlL : st.2.2.2.1.length = numComps)
    (hnL : st.2.2.2.2.1.length = maxNodes) (hxL : st.2.2.2.2.2.length = maxNodes)
    (hcap : st.1 + bLen ≤ maxNodes)
    (hlast_ne : ∀ cid < numComps, st.2.2.2.1.getD cid 0 ≠ t)
    (hch_lt0 : ∀ cid < numComps, ∀ k < st.2.2.1.getD cid 0,
      refGraftChainAt st.2.2.2.2.2 (st.2.1.getD cid 0) k < st.1) :
    ∀ m ≤ bLen,
      let r := refGraftCollectCNBagModel t bagRow inXL mapV compId m st
      r.1 ≤ st.1 + m ∧ st.1 ≤ r.1 ∧
      r.2.1.length = numComps ∧ r.2.2.1.length = numComps ∧ r.2.2.2.1.length = numComps ∧
      r.2.2.2.2.1.length = maxNodes ∧ r.2.2.2.2.2.length = maxNodes ∧
      (∀ e < st.1, r.2.2.2.2.1.getD e 0 = st.2.2.2.2.1.getD e 0 ∧
        r.2.2.2.2.2.getD e 0 = st.2.2.2.2.2.getD e 0) ∧
      (∀ e, st.1 ≤ e → e < r.1 → r.2.2.2.2.1.getD e 0 = t) ∧
      (∀ cid < numComps,
        (r.2.2.2.1.getD cid 0 = t ↔
          ∃ j < m, inXL.getD (bagRow.getD j 0) 0 = 0 ∧
            compId.getD (mapV.getD (bagRow.getD j 0) 0 - 1) 0 = cid)) ∧
      (∀ cid < numComps,
        if r.2.2.2.1.getD cid 0 = t then
          r.2.2.1.getD cid 0 = st.2.2.1.getD cid 0 + 1 ∧
          st.1 ≤ r.2.1.getD cid 0 ∧ r.2.1.getD cid 0 < r.1 ∧
          (∀ k < st.2.2.1.getD cid 0,
            refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) (k + 1) =
              refGraftChainAt st.2.2.2.2.2 (st.2.1.getD cid 0) k)
        else
          r.2.2.1.getD cid 0 = st.2.2.1.getD cid 0 ∧
          r.2.1.getD cid 0 = st.2.1.getD cid 0 ∧
          (∀ k < st.2.2.1.getD cid 0,
            refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k =
              refGraftChainAt st.2.2.2.2.2 (st.2.1.getD cid 0) k)) ∧
      (∀ e, st.1 ≤ e → e < r.1 →
        ∃ cid < numComps, r.2.2.2.1.getD cid 0 = t ∧ r.2.1.getD cid 0 = e) ∧
      (∀ c1 c2, c1 < numComps → c2 < numComps →
        r.2.2.2.1.getD c1 0 = t → r.2.2.2.1.getD c2 0 = t →
        r.2.1.getD c1 0 = r.2.1.getD c2 0 → c1 = c2) := by
  intro m; induction m with
  | zero =>
    intro _
    dsimp only [refGraftCollectCNBagModel]
    refine ⟨by wr_omega, le_rfl, hhL, hcL, hlL, hnL, hxL, fun _ _ => ⟨rfl, rfl⟩,
      fun _ h1 h2 => by wr_omega,
      fun cid hcid => ⟨fun h => absurd h (hlast_ne cid hcid), fun ⟨_, h, _⟩ => by wr_omega⟩,
      fun cid hcid => by rw [ite_eq_right_iff.mpr fun h => absurd h (hlast_ne cid hcid)]; exact ⟨rfl, rfl, fun _ _ => rfl⟩,
      fun _ h1 h2 => by wr_omega,
      fun c1 _ hc1 _ h1 => absurd h1 (hlast_ne c1 hc1)⟩
  | succ m ih =>
    intro hm
    obtain ⟨hr_le, hr_ge, hr_hL, hr_cL, hr_lL, hr_nL, hr_xL, hr_pres, hr_newT, hr_last, hr_ch, hr_surj, hr_inj⟩ :=
      ih (by wr_omega)
    dsimp only [refGraftCollectCNBagModel]
    wr_set r := refGraftCollectCNBagModel t bagRow inXL mapV compId m st
    wr_set v := bagRow.getD m 0
    have hr_ch_lt : ∀ cid < numComps, ∀ k < r.2.2.1.getD cid 0,
        refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k < r.1 := by
      intro cid hcid k hk
      have hspec := hr_ch cid hcid
      split_ifs at hspec with ht_c
      · cases k with
        | zero => exact hspec.2.2.1
        | succ k =>
          rw [hspec.2.2.2 k (by wr_omega)]
          exact lt_of_lt_of_le (hch_lt0 cid hcid k (by wr_omega)) hr_ge
      · rw [hspec.2.2 k (by wr_omega)]
        exact lt_of_lt_of_le (hch_lt0 cid hcid k (by wr_omega)) hr_ge
    by_cases hv0 : inXL.getD v 0 = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hv0 h]
      wr_set cid0 := compId.getD (mapV.getD v 0 - 1) 0
      have hcid0_lt : cid0 < numComps := hvOk m (by wr_omega) hv0
      by_cases hneT : r.2.2.2.1.getD cid0 0 ≠ t
      · rw [ite_eq_left_iff.mpr fun h => absurd hneT h]; dsimp only
        have hr1_lt : r.1 < maxNodes := by wr_omega
        have hch_cid0 := hr_ch cid0 hcid0_lt
        simp only [hneT, ↓reduceIte] at hch_cid0
        refine ⟨by wr_omega, by wr_omega, by simp [hr_hL], by simp [hr_cL], by simp [hr_lL],
          by simp [hr_nL], by simp [hr_xL], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          constructor
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_nL]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hr_nL]; wr_omega)]
            exact (hr_pres e he).1
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_xL]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hr_xL]; wr_omega)]
            exact (hr_pres e he).2
        · intro e he1 he2
          by_cases her : e = r.1
          · subst e
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_nL]; exact hr1_lt), List.getElem_set_self]
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_nL]; wr_omega),
              List.getElem_set_ne (Ne.symm her), ← List.getD_eq_getElem _ _ (by rw [hr_nL]; wr_omega)]
            exact hr_newT e he1 (by wr_omega)
        · intro cid hcid
          by_cases hceq : cid = cid0
          · subst cid
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hcid0_lt), List.getElem_set_self]
            exact ⟨fun _ => ⟨m, by wr_omega, hv0, rfl⟩, fun _ => rfl⟩
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hcid),
              List.getElem_set_ne (Ne.symm hceq), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hcid)]
            rw [hr_last cid hcid]
            constructor
            · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by wr_omega, h1, h2⟩
            · rintro ⟨j, hj, h1, h2⟩
              by_cases hjm : j < m
              · exact ⟨j, hjm, h1, h2⟩
              · have : j = m := by wr_omega
                subst this
                exact absurd h2.symm hceq
        · intro cid hcid
          by_cases hceq : cid = cid0
          · subst cid
            have hl_self : (r.2.2.2.1.set cid0 t).getD cid0 0 = t := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hcid0_lt), List.getElem_set_self]
            have hh_self : (r.2.1.set cid0 r.1).getD cid0 0 = r.1 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hcid0_lt), List.getElem_set_self]
            have hc_self : (r.2.2.1.set cid0 (r.2.2.1.getD cid0 0 + 1)).getD cid0 0 = r.2.2.1.getD cid0 0 + 1 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_cL]; exact hcid0_lt), List.getElem_set_self]
            rw [ite_eq_left_iff.mpr fun h => absurd hl_self h, hh_self, hc_self, hch_cid0.1]
            refine ⟨rfl, hr_ge, by wr_omega, fun k hk => ?_⟩
            rw [refGraftChainAt_push (by rw [hr_xL]; exact hr1_lt) k
              (fun j hj => hr_ch_lt cid0 hcid0_lt j (by wr_omega))]
            exact hch_cid0.2.2 k hk
          · have hl_ne : (r.2.2.2.1.set cid0 t).getD cid 0 = r.2.2.2.1.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hcid),
                List.getElem_set_ne (Ne.symm hceq), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hcid)]
            have hh_ne : (r.2.1.set cid0 r.1).getD cid 0 = r.2.1.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hcid),
                List.getElem_set_ne (Ne.symm hceq), ← List.getD_eq_getElem _ _ (by rw [hr_hL]; exact hcid)]
            have hc_ne : (r.2.2.1.set cid0 (r.2.2.1.getD cid0 0 + 1)).getD cid 0 = r.2.2.1.getD cid 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_cL]; exact hcid),
                List.getElem_set_ne (Ne.symm hceq), ← List.getD_eq_getElem _ _ (by rw [hr_cL]; exact hcid)]
            rw [hl_ne, hh_ne, hc_ne]
            have hspec := hr_ch cid hcid
            split_ifs at hspec ⊢ with ht_c
            · refine ⟨hspec.1, hspec.2.1, by wr_omega, fun k hk => ?_⟩
              rw [refGraftChainAt_set_ge le_rfl (k + 1) (fun j hj => hr_ch_lt cid hcid j (by wr_omega))]
              exact hspec.2.2.2 k hk
            · refine ⟨hspec.1, hspec.2.1, fun k hk => ?_⟩
              rw [refGraftChainAt_set_ge le_rfl k (fun j hj => hr_ch_lt cid hcid j (by wr_omega))]
              exact hspec.2.2 k hk
        · intro e he1 he2
          by_cases her : e = r.1
          · subst e
            refine ⟨cid0, hcid0_lt, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hcid0_lt), List.getElem_set_self]
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hcid0_lt), List.getElem_set_self]
          · obtain ⟨cid, hcid, hlt, hhd⟩ := hr_surj e he1 (by wr_omega)
            have hne_c : cid ≠ cid0 := fun h => by rw [h] at hlt; exact hneT hlt
            refine ⟨cid, hcid, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hcid),
                List.getElem_set_ne (Ne.symm hne_c), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hcid), hlt]
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hcid),
                List.getElem_set_ne (Ne.symm hne_c), ← List.getD_eq_getElem _ _ (by rw [hr_hL]; exact hcid), hhd]
        · intro c1 c2 hc1 hc2 hl1 hl2 hhEq
          by_cases h1 : c1 = cid0 <;> by_cases h2 : c2 = cid0
          · exact h1.trans h2.symm
          · subst h1
            have hh1 : (r.2.1.set cid0 r.1).getD cid0 0 = r.1 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hcid0_lt), List.getElem_set_self]
            have hh2 : (r.2.1.set cid0 r.1).getD c2 0 = r.2.1.getD c2 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hc2),
                List.getElem_set_ne (Ne.symm h2), ← List.getD_eq_getElem _ _ (by rw [hr_hL]; exact hc2)]
            rw [hh1, hh2] at hhEq
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hc2),
              List.getElem_set_ne (Ne.symm h2), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hc2)] at hl2
            have hspec := hr_ch c2 hc2; rw [ite_eq_left_iff.mpr fun h => absurd hl2 h] at hspec; wr_omega
          · subst h2
            have hh1 : (r.2.1.set cid0 r.1).getD c1 0 = r.2.1.getD c1 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hc1),
                List.getElem_set_ne (Ne.symm h1), ← List.getD_eq_getElem _ _ (by rw [hr_hL]; exact hc1)]
            have hh2 : (r.2.1.set cid0 r.1).getD cid0 0 = r.1 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hcid0_lt), List.getElem_set_self]
            rw [hh1, hh2] at hhEq
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hc1),
              List.getElem_set_ne (Ne.symm h1), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hc1)] at hl1
            have hspec := hr_ch c1 hc1; rw [ite_eq_left_iff.mpr fun h => absurd hl1 h] at hspec; wr_omega
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hc1),
              List.getElem_set_ne (Ne.symm h1), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hc1)] at hl1
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_lL]; exact hc2),
              List.getElem_set_ne (Ne.symm h2), ← List.getD_eq_getElem _ _ (by rw [hr_lL]; exact hc2)] at hl2
            have hh1 : (r.2.1.set cid0 r.1).getD c1 0 = r.2.1.getD c1 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hc1),
                List.getElem_set_ne (Ne.symm h1), ← List.getD_eq_getElem _ _ (by rw [hr_hL]; exact hc1)]
            have hh2 : (r.2.1.set cid0 r.1).getD c2 0 = r.2.1.getD c2 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_hL]; exact hc2),
                List.getElem_set_ne (Ne.symm h2), ← List.getD_eq_getElem _ _ (by rw [hr_hL]; exact hc2)]
            rw [hh1, hh2] at hhEq
            exact hr_inj c1 c2 hc1 hc2 hl1 hl2 hhEq
      · rw [ite_eq_right_iff.mpr fun h => absurd h hneT]
        have heqT : r.2.2.2.1.getD cid0 0 = t := Classical.byContradiction hneT
        refine ⟨by wr_omega, hr_ge, hr_hL, hr_cL, hr_lL, hr_nL, hr_xL, hr_pres, hr_newT, ?_, hr_ch, hr_surj, hr_inj⟩
        intro cid hcid; rw [hr_last cid hcid]
        constructor
        · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by wr_omega, h1, h2⟩
        · rintro ⟨j, hj, h1, h2⟩
          by_cases hjm : j < m
          · exact ⟨j, hjm, h1, h2⟩
          · have : j = m := by wr_omega
            subst this
            have hceq : cid = cid0 := h2.symm
            subst hceq; exact (hr_last cid0 hcid0_lt).mp heqT
    · rw [ite_eq_right_iff.mpr fun h => absurd h hv0]
      refine ⟨by wr_omega, hr_ge, hr_hL, hr_cL, hr_lL, hr_nL, hr_xL, hr_pres, hr_newT, ?_, hr_ch, hr_surj, hr_inj⟩
      intro cid hcid; rw [hr_last cid hcid]
      constructor
      · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by wr_omega, h1, h2⟩
      · rintro ⟨j, hj, h1, h2⟩
        by_cases hjm : j < m
        · exact ⟨j, hjm, h1, h2⟩
        · have : j = m := by wr_omega
          subst this
          exact absurd h1 hv0

/-- Full Phase 2b-1 semantic bridge: `refGraftCollectCNModel` builds a valid `RefGraftCNOut`. -/
noncomputable def refGraft_collectCN_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes : ℕ} {nid : V → ℕ}
    {blkL blL bagFlat inXL cnNode0 cnNext0 : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c ω X)
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap) (hVGn : ∀ v ∈ VG, v < n)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (hmax : nTot * B ≤ maxNodes)
    (hnode0 : cnNode0.length = maxNodes) (hnext0 : cnNext0.length = maxNodes) :
    let r := refGraftCollectCNModel nTot p1.numComps cap B maxNodes
      p1.expOrd blL bagFlat inXL p1.mapV p1.compId cnNode0 cnNext0
    { cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1 //
      cn.nCN = r.1 ∧ cn.compHead = r.2.1 ∧ cn.compCount = r.2.2.1 ∧
      cn.cnNode = r.2.2.2.2.1 ∧ cn.cnNext = r.2.2.2.2.2 } := by
  wr_set D := AT.toRootedTD
  wr_set F := exploration G VG D Tpref X
  wr_set N_H := p1.numV + nBlk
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
  have hexp_surj : ∀ x ∈ F, ∃ i < nTot, p1.expOrd.getD i 0 = nid x := fun x hxF => by
    have hmem : nid x ∈ p1.expOrd.take nTot := (p1.hexp_mem (nid x)).mpr ⟨x, hxF, rfl⟩
    obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hi
    rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)] at hval
    exact ⟨i, by wr_omega, hval⟩
  have hexp_inj : ∀ i j, i < nTot → j < nTot → p1.expOrd.getD i 0 = p1.expOrd.getD j 0 → i = j := by
    intro i j hi hj hEq
    have hnd_inj := List.nodup_iff_injective_getElem.mp p1.hexp_nd
    have hget : (p1.expOrd.take nTot)[i]'(by rw [List.length_take]; wr_omega) =
        (p1.expOrd.take nTot)[j]'(by rw [List.length_take]; wr_omega) := by
      rw [List.getElem_take, List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega), hEq]
    exact congrArg Fin.val (hnd_inj (a₁ := ⟨i, by rw [List.length_take]; wr_omega⟩)
      (a₂ := ⟨j, by rw [List.length_take]; wr_omega⟩) hget)
  have hcomp_get0 : ∀ u < N_H, p1.compId.getD u 0 = p1.compId.getD u N_H := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu),
      List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu)]
  have hexpOk : ∀ i < nTot,
      let t := p1.expOrd.getD i 0
      blL.getD t 0 ≤ B ∧
      ∀ j < blL.getD t 0,
        let v := (flatRow bagFlat B t).getD j 0
        inXL.getD v 0 = 0 → p1.compId.getD (p1.mapV.getD v 0 - 1) 0 < p1.numComps := by
    intro i hi
    obtain ⟨x, hxF, hx_eq⟩ := hexp_in i hi
    dsimp only; rw [hx_eq, (hbl x).1, hbag x]
    refine ⟨(hbl x).2, fun j hj hv0 => ?_⟩
    have hlen : ((AT.bag x).sort (· ≤ ·)).length = (AT.bag x).card := Finset.length_sort _
    have hget : (encodeBagRow B (AT.bag x)).getD j 0 = ((AT.bag x).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) := by
      unfold encodeBagRow
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_replicate, hlen]; have := (hbl x).2; wr_omega),
        List.getElem_append_left (by rw [hlen]; exact hj)]
    wr_set v := (encodeBagRow B (D.bag x)).getD j 0
    have hv_bag : v ∈ D.bag x := by
      rw [hget]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hvVG : v ∈ VG := hAT.1.1 x hv_bag
    have hvX : v ∉ X := by
      intro hx; rw [hinX v (hVGn v hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
    have hvFX : v ∈ D.bags F \ X := Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨x, hxF, hv_bag⟩, hvX⟩
    have hpos := (p1.hmapV_pos_iff v (hVGn v hvVG)).mpr hvFX
    have hlt_v := (p1.hmapV_inv v (hVGn v hvVG) hpos).1
    rw [hcomp_get0 _ (by wr_omega)]; exact p1.hcompId_lt _ (by wr_omega)
  -- Initial state
  wr_set st0 : RefGraftCNState :=
    (0, List.replicate p1.numComps maxNodes, List.replicate p1.numComps 0,
     List.replicate p1.numComps cap, cnNode0, cnNext0)
  have hloop_props := refGraftCollectCNLoop_props nTot p1.numComps B maxNodes
    p1.expOrd blL bagFlat inXL p1.mapV p1.compId hmax hexpOk st0 rfl
    (List.length_replicate) (List.length_replicate) (List.length_replicate) hnode0 hnext0
    (by simp [st0]) nTot le_rfl
  -- Outer loop semantic induction over i ≤ nTot
  have hInv : ∀ m ≤ nTot,
      let r := refGraftCollectCNLoop B p1.expOrd blL bagFlat inXL p1.mapV p1.compId m st0
      r.1 ≤ m * B ∧
      r.2.1.length = p1.numComps ∧ r.2.2.1.length = p1.numComps ∧ r.2.2.2.1.length = p1.numComps ∧
      r.2.2.2.2.1.length = maxNodes ∧ r.2.2.2.2.2.length = maxNodes ∧
      (∀ cid < p1.numComps, r.2.2.2.1.getD cid 0 = cap ∨ ∃ i < m, r.2.2.2.1.getD cid 0 = p1.expOrd.getD i 0) ∧
      (∀ cid < p1.numComps, ∀ k < r.2.2.1.getD cid 0,
        refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k < r.1) ∧
      (∀ e < r.1, ∃ i < m, r.2.2.2.2.1.getD e 0 = p1.expOrd.getD i 0) ∧
      (∀ cid < p1.numComps, ∀ k₁ k₂, k₁ < k₂ → k₂ < r.2.2.1.getD cid 0 →
        ∀ i₁ i₂, i₁ < m → i₂ < m →
          r.2.2.2.2.1.getD (refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k₁) 0 = p1.expOrd.getD i₁ 0 →
          r.2.2.2.2.1.getD (refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k₂) 0 = p1.expOrd.getD i₂ 0 →
          i₂ < i₁) ∧
      (∀ cid < p1.numComps, ∀ i < m,
        (∃ k < r.2.2.1.getD cid 0,
          r.2.2.2.2.1.getD (refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k) 0 = p1.expOrd.getD i 0) ↔
        ∃ j < blL.getD (p1.expOrd.getD i 0) 0,
          let v := (flatRow bagFlat B (p1.expOrd.getD i 0)).getD j 0
          inXL.getD v 0 = 0 ∧ p1.compId.getD (p1.mapV.getD v 0 - 1) 0 = cid) ∧
      (∀ e < r.1, ∃ cid < p1.numComps, ∃ k < r.2.2.1.getD cid 0,
        refGraftChainAt r.2.2.2.2.2 (r.2.1.getD cid 0) k = e) ∧
      (∀ c1 c2, c1 < p1.numComps → c2 < p1.numComps →
        ∀ k1 < r.2.2.1.getD c1 0, ∀ k2 < r.2.2.1.getD c2 0,
        refGraftChainAt r.2.2.2.2.2 (r.2.1.getD c1 0) k1 =
          refGraftChainAt r.2.2.2.2.2 (r.2.1.getD c2 0) k2 → c1 = c2 ∧ k1 = k2) := by
    intro m; induction m with
    | zero =>
      intro _
      dsimp only [refGraftCollectCNLoop, st0]
      refine ⟨by wr_omega, List.length_replicate, List.length_replicate, List.length_replicate, hnode0, hnext0,
        fun cid hcid => Or.inl (by rw [List.getD_eq_getElem _ _ (by simp; exact hcid), List.getElem_replicate]),
        fun cid hcid k hk => by rw [List.getD_eq_getElem _ _ (by simp; exact hcid), List.getElem_replicate] at hk; wr_omega,
        fun _ h => by wr_omega,
        fun _ _ _ _ _ _ _ _ h => by wr_omega,
        fun _ _ _ h => by wr_omega,
        fun _ h => by wr_omega,
        fun c1 _ hc1 _ k1 hk1 => by rw [List.getD_eq_getElem _ _ (by simp; exact hc1), List.getElem_replicate] at hk1; wr_omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hr_le, hr_hL, hr_cL, hr_lL, hr_nL, hr_xL, hr_last_in, hr_ch_lt, hr_e_in, hr_dec, hr_mem, hr_surj, hr_disj⟩ :=
        ih (by wr_omega)
      dsimp only [refGraftCollectCNLoop]
      wr_set r := refGraftCollectCNLoop B p1.expOrd blL bagFlat inXL p1.mapV p1.compId m st0
      wr_set tm := p1.expOrd.getD m 0
      obtain ⟨xm, hxmF, hxm_eq⟩ := hexp_in m (by wr_omega)
      have htm_lt : tm < cap := by dsimp only [tm]; rw [hxm_eq]; exact hlt xm
      have hbl_m : blL.getD tm 0 ≤ B := (hexpOk m (by wr_omega)).1
      have hvOk_m := (hexpOk m (by wr_omega)).2
      have hcap_m : r.1 + blL.getD tm 0 ≤ maxNodes := by
        have h1 : (m + 1) * B ≤ nTot * B := Nat.mul_le_mul_right B hm
        have h2 : (m + 1) * B = m * B + B := by ring
        wr_omega
      have hlast_ne : ∀ cid < p1.numComps, r.2.2.2.1.getD cid 0 ≠ tm := by
        intro cid hcid hEq
        rcases hr_last_in cid hcid with hc | ⟨i, hi, hi_eq⟩
        · rw [hc] at hEq; wr_omega
        · rw [hi_eq] at hEq
          have := hexp_inj i m (by wr_omega) (by wr_omega) hEq; wr_omega
      have hbag_res := refGraft_collectCNBag_inv
        hvOk_m r hr_hL hr_cL hr_lL hr_nL hr_xL hcap_m hlast_ne hr_ch_lt (blL.getD tm 0) le_rfl
      obtain ⟨hb_le, hb_ge, hb_hL, hb_cL, hb_lL, hb_nL, hb_xL, hb_pres, hb_newT, hb_last, hb_ch, hb_surj, hb_inj⟩ := hbag_res
      wr_set r' := refGraftCollectCNBagModel tm (flatRow bagFlat B tm) inXL p1.mapV p1.compId (blL.getD tm 0) r
      have h1_le : r'.1 ≤ (m + 1) * B := by
        have h2 : (m + 1) * B = m * B + B := by ring
        wr_omega
      have hch_lt' : ∀ cid < p1.numComps, ∀ k < r'.2.2.1.getD cid 0,
          refGraftChainAt r'.2.2.2.2.2 (r'.2.1.getD cid 0) k < r'.1 := by
        intro cid hcid k hk
        have hsp := hb_ch cid hcid
        split_ifs at hsp with ht_c
        · cases k with
          | zero => exact hsp.2.2.1
          | succ k =>
            rw [hsp.2.2.2 k (by wr_omega)]
            exact lt_of_lt_of_le (hr_ch_lt cid hcid k (by wr_omega)) hb_ge
        · rw [hsp.2.2 k (by wr_omega)]
          exact lt_of_lt_of_le (hr_ch_lt cid hcid k (by wr_omega)) hb_ge
      refine ⟨h1_le, hb_hL, hb_cL, hb_lL, hb_nL, hb_xL, ?_, hch_lt', ?_, ?_, ?_, ?_, ?_⟩
      · intro cid hcid
        by_cases ht_c : r'.2.2.2.1.getD cid 0 = tm
        · exact Or.inr ⟨m, by wr_omega, ht_c⟩
        · -- last was unchanged because cid wasn't pushed; use hr_last_in
          have hnot_ex : ¬ ∃ j < blL.getD tm 0,
              inXL.getD ((flatRow bagFlat B tm).getD j 0) 0 = 0 ∧
                p1.compId.getD (p1.mapV.getD ((flatRow bagFlat B tm).getD j 0) 0 - 1) 0 = cid :=
            fun h => ht_c ((hb_last cid hcid).mpr h)
          -- Show r'.2.2.2.1.getD cid 0 = r.2.2.2.1.getD cid 0 by induction on bag step
          have hlast_eq : ∀ q ≤ blL.getD tm 0,
              (∀ j < q, ¬ (inXL.getD ((flatRow bagFlat B tm).getD j 0) 0 = 0 ∧
                p1.compId.getD (p1.mapV.getD ((flatRow bagFlat B tm).getD j 0) 0 - 1) 0 = cid)) →
              (refGraftCollectCNBagModel tm (flatRow bagFlat B tm) inXL p1.mapV p1.compId q r).2.2.2.1.getD cid 0 =
                r.2.2.2.1.getD cid 0 := by
            intro q; induction q with
            | zero => intro _ _; rfl
            | succ q ihq =>
              intro hq hno
              dsimp only [refGraftCollectCNBagModel]
              have hprev := ihq (by wr_omega) (fun j hj => hno j (by wr_omega))
              have hlen_q := (refGraft_collectCNBag_inv
                hvOk_m r hr_hL hr_cL hr_lL hr_nL hr_xL hcap_m hlast_ne hr_ch_lt q
                (by dsimp only [tm] at hq; wr_omega)).2.2.2.2.1
              split_ifs with h1 h2
              · have hne_c : p1.compId.getD (p1.mapV.getD ((flatRow bagFlat B tm).getD q 0) 0 - 1) 0 ≠ cid :=
                  fun hEq => hno q (by wr_omega) ⟨h1, hEq⟩
                rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_q]; exact hcid),
                  List.getElem_set_ne hne_c, ← List.getD_eq_getElem _ _ (by rw [hlen_q]; exact hcid), hprev]
              · exact hprev
              · exact hprev
          rw [hlast_eq (blL.getD tm 0) le_rfl (fun j hj h => hnot_ex ⟨j, hj, h⟩)]
          rcases hr_last_in cid hcid with h | ⟨i, hi, hi_eq⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, by wr_omega, hi_eq⟩
      · intro e he
        by_cases her : e < r.1
        · rw [(hb_pres e her).1]
          obtain ⟨i, hi, hi_eq⟩ := hr_e_in e her
          exact ⟨i, by wr_omega, hi_eq⟩
        · exact ⟨m, by wr_omega, hb_newT e (by wr_omega) he⟩
      · intro cid hcid k₁ k₂ hk12 hk2 i₁ i₂ hi₁ hi₂ heq₁ heq₂
        have hsp := hb_ch cid hcid
        split_ifs at hsp with ht_c
        · cases k₁ with
          | zero =>
            cases k₂ with
            | zero => wr_omega
            | succ k₂' =>
              have he1_eq : refGraftChainAt r'.2.2.2.2.2 (r'.2.1.getD cid 0) 0 = r'.2.1.getD cid 0 := rfl
              rw [he1_eq, hb_newT _ hsp.2.1 hsp.2.2.1] at heq₁
              have hi₁_eq : i₁ = m := hexp_inj i₁ m (by wr_omega) (by wr_omega) heq₁.symm
              rw [hsp.2.2.2 k₂' (by wr_omega)] at heq₂
              have he2_lt := hr_ch_lt cid hcid k₂' (by wr_omega)
              rw [(hb_pres _ he2_lt).1] at heq₂
              obtain ⟨i₂', hi₂', hi₂'_eq⟩ := hr_e_in _ he2_lt
              have hi₂_eq : i₂ = i₂' := hexp_inj i₂ i₂' (by wr_omega) (by wr_omega) (heq₂.symm.trans hi₂'_eq)
              wr_omega
          | succ k₁' =>
            cases k₂ with
            | zero => wr_omega
            | succ k₂' =>
              rw [hsp.2.2.2 k₁' (by wr_omega)] at heq₁
              rw [hsp.2.2.2 k₂' (by wr_omega)] at heq₂
              have he1_lt := hr_ch_lt cid hcid k₁' (by wr_omega)
              have he2_lt := hr_ch_lt cid hcid k₂' (by wr_omega)
              rw [(hb_pres _ he1_lt).1] at heq₁
              rw [(hb_pres _ he2_lt).1] at heq₂
              obtain ⟨i₁', hi₁', hi₁'_eq⟩ := hr_e_in _ he1_lt
              obtain ⟨i₂', hi₂', hi₂'_eq⟩ := hr_e_in _ he2_lt
              have hi₁_eq : i₁ = i₁' := hexp_inj i₁ i₁' (by wr_omega) (by wr_omega) (heq₁.symm.trans hi₁'_eq)
              have hi₂_eq : i₂ = i₂' := hexp_inj i₂ i₂' (by wr_omega) (by wr_omega) (heq₂.symm.trans hi₂'_eq)
              subst hi₁_eq hi₂_eq
              exact hr_dec cid hcid k₁' k₂' (by wr_omega) (by wr_omega) i₁ i₂ hi₁' hi₂' hi₁'_eq hi₂'_eq
        · rw [hsp.2.2 k₁ (by wr_omega)] at heq₁
          rw [hsp.2.2 k₂ (by wr_omega)] at heq₂
          have he1_lt := hr_ch_lt cid hcid k₁ (by wr_omega)
          have he2_lt := hr_ch_lt cid hcid k₂ (by wr_omega)
          rw [(hb_pres _ he1_lt).1] at heq₁
          rw [(hb_pres _ he2_lt).1] at heq₂
          obtain ⟨i₁', hi₁', hi₁'_eq⟩ := hr_e_in _ he1_lt
          obtain ⟨i₂', hi₂', hi₂'_eq⟩ := hr_e_in _ he2_lt
          have hi₁_eq : i₁ = i₁' := hexp_inj i₁ i₁' (by wr_omega) (by wr_omega) (heq₁.symm.trans hi₁'_eq)
          have hi₂_eq : i₂ = i₂' := hexp_inj i₂ i₂' (by wr_omega) (by wr_omega) (heq₂.symm.trans hi₂'_eq)
          subst hi₁_eq hi₂_eq
          exact hr_dec cid hcid k₁ k₂ hk12 (by wr_omega) i₁ i₂ hi₁' hi₂' hi₁'_eq hi₂'_eq
      · intro cid hcid i hi
        have hsp := hb_ch cid hcid
        by_cases him : i < m
        · rw [← hr_mem cid hcid i him]
          split_ifs at hsp with ht_c
          · constructor
            · rintro ⟨k, hk, hkeq⟩
              cases k with
              | zero =>
                change r'.2.2.2.2.1.getD (r'.2.1.getD cid 0) 0 = _ at hkeq
                rw [hb_newT _ hsp.2.1 hsp.2.2.1] at hkeq
                have := hexp_inj m i (by wr_omega) (by wr_omega) hkeq; wr_omega
              | succ k' =>
                rw [hsp.2.2.2 k' (by wr_omega)] at hkeq
                rw [(hb_pres _ (hr_ch_lt cid hcid k' (by wr_omega))).1] at hkeq
                exact ⟨k', by wr_omega, hkeq⟩
            · rintro ⟨k', hk', hkeq⟩
              refine ⟨k' + 1, by wr_omega, ?_⟩
              rw [hsp.2.2.2 k' hk', (hb_pres _ (hr_ch_lt cid hcid k' hk')).1, hkeq]
          · constructor
            · rintro ⟨k, hk, hkeq⟩
              rw [hsp.2.2 k (by wr_omega), (hb_pres _ (hr_ch_lt cid hcid k (by wr_omega))).1] at hkeq
              exact ⟨k, by wr_omega, hkeq⟩
            · rintro ⟨k, hk, hkeq⟩
              refine ⟨k, by wr_omega, ?_⟩
              rw [hsp.2.2 k hk, (hb_pres _ (hr_ch_lt cid hcid k hk)).1, hkeq]
        · have him_eq : i = m := by wr_omega
          subst i
          rw [← hb_last cid hcid]
          split_ifs at hsp with ht_c
          · exact ⟨fun _ => ht_c, fun _ => ⟨0, by wr_omega, hb_newT _ hsp.2.1 hsp.2.2.1⟩⟩
          · constructor
            · rintro ⟨k, hk, hkeq⟩
              rw [hsp.2.2 k (by wr_omega), (hb_pres _ (hr_ch_lt cid hcid k (by wr_omega))).1] at hkeq
              obtain ⟨i', hi', hi'_eq⟩ := hr_e_in _ (hr_ch_lt cid hcid k (by wr_omega))
              have := hexp_inj i' m (by wr_omega) (by wr_omega) (hi'_eq.symm.trans hkeq); wr_omega
            · intro h; exact absurd h ht_c
      · intro e he
        by_cases her : e < r.1
        · obtain ⟨cid, hcid, k, hk, hkeq⟩ := hr_surj e her
          have hsp := hb_ch cid hcid
          split_ifs at hsp with ht_c
          · exact ⟨cid, hcid, k + 1, by wr_omega, by rw [hsp.2.2.2 k hk, hkeq]⟩
          · exact ⟨cid, hcid, k, by wr_omega, by rw [hsp.2.2 k hk, hkeq]⟩
        · obtain ⟨cid, hcid, hlt, hhd⟩ := hb_surj e (by wr_omega) he
          have hsp := hb_ch cid hcid; simp only [hlt, ↓reduceIte] at hsp
          exact ⟨cid, hcid, 0, by wr_omega, hhd⟩
      · intro c1 c2 hc1 hc2 k1 hk1 k2 hk2 hEq
        have hsp1 := hb_ch c1 hc1
        have hsp2 := hb_ch c2 hc2
        split_ifs at hsp1 with ht1 <;> split_ifs at hsp2 with ht2
        · cases k1 with
          | zero =>
            cases k2 with
            | zero => exact ⟨hb_inj c1 c2 hc1 hc2 ht1 ht2 hEq, rfl⟩
            | succ k2' =>
              change r'.2.1.getD c1 0 = _ at hEq
              rw [hsp2.2.2.2 k2' (by wr_omega)] at hEq
              have := hr_ch_lt c2 hc2 k2' (by wr_omega); wr_omega
          | succ k1' =>
            cases k2 with
            | zero =>
              change _ = r'.2.1.getD c2 0 at hEq
              rw [hsp1.2.2.2 k1' (by wr_omega)] at hEq
              have := hr_ch_lt c1 hc1 k1' (by wr_omega); wr_omega
            | succ k2' =>
              rw [hsp1.2.2.2 k1' (by wr_omega), hsp2.2.2.2 k2' (by wr_omega)] at hEq
              obtain ⟨hc, hk⟩ := hr_disj c1 c2 hc1 hc2 k1' (by wr_omega) k2' (by wr_omega) hEq
              exact ⟨hc, congrArg Nat.succ hk⟩
        · cases k1 with
          | zero =>
            change r'.2.1.getD c1 0 = _ at hEq
            rw [hsp2.2.2 k2 (by wr_omega)] at hEq
            have := hr_ch_lt c2 hc2 k2 (by wr_omega); wr_omega
          | succ k1' =>
            rw [hsp1.2.2.2 k1' (by wr_omega), hsp2.2.2 k2 (by wr_omega)] at hEq
            obtain ⟨hc, _⟩ := hr_disj c1 c2 hc1 hc2 k1' (by wr_omega) k2 (by wr_omega) hEq
            subst hc; exact absurd ht1 ht2
        · cases k2 with
          | zero =>
            change _ = r'.2.1.getD c2 0 at hEq
            rw [hsp1.2.2 k1 (by wr_omega)] at hEq
            have := hr_ch_lt c1 hc1 k1 (by wr_omega); wr_omega
          | succ k2' =>
            rw [hsp1.2.2 k1 (by wr_omega), hsp2.2.2.2 k2' (by wr_omega)] at hEq
            obtain ⟨hc, _⟩ := hr_disj c1 c2 hc1 hc2 k1 (by wr_omega) k2' (by wr_omega) hEq
            subst hc; exact absurd ht2 ht1
        · rw [hsp1.2.2 k1 (by wr_omega), hsp2.2.2 k2 (by wr_omega)] at hEq
          exact hr_disj c1 c2 hc1 hc2 k1 (by wr_omega) k2 (by wr_omega) hEq
  -- Extract final state
  wr_set rFin := refGraftCollectCNLoop B p1.expOrd blL bagFlat inXL p1.mapV p1.compId nTot st0
  have hInvFin := hInv nTot le_rfl
  dsimp only at hInvFin
  change rFin.1 ≤ nTot * B ∧
      rFin.2.1.length = p1.numComps ∧ rFin.2.2.1.length = p1.numComps ∧ rFin.2.2.2.1.length = p1.numComps ∧
      rFin.2.2.2.2.1.length = maxNodes ∧ rFin.2.2.2.2.2.length = maxNodes ∧
      (∀ cid < p1.numComps, rFin.2.2.2.1.getD cid 0 = cap ∨ ∃ i < nTot, rFin.2.2.2.1.getD cid 0 = p1.expOrd.getD i 0) ∧
      (∀ cid < p1.numComps, ∀ k < rFin.2.2.1.getD cid 0,
        refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k < rFin.1) ∧
      (∀ e < rFin.1, ∃ i < nTot, rFin.2.2.2.2.1.getD e 0 = p1.expOrd.getD i 0) ∧
      (∀ cid < p1.numComps, ∀ k₁ k₂, k₁ < k₂ → k₂ < rFin.2.2.1.getD cid 0 →
        ∀ i₁ i₂, i₁ < nTot → i₂ < nTot →
          rFin.2.2.2.2.1.getD (refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k₁) 0 = p1.expOrd.getD i₁ 0 →
          rFin.2.2.2.2.1.getD (refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k₂) 0 = p1.expOrd.getD i₂ 0 →
          i₂ < i₁) ∧
      (∀ cid < p1.numComps, ∀ i < nTot,
        (∃ k < rFin.2.2.1.getD cid 0,
          rFin.2.2.2.2.1.getD (refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k) 0 = p1.expOrd.getD i 0) ↔
        ∃ j < blL.getD (p1.expOrd.getD i 0) 0,
          let v := (flatRow bagFlat B (p1.expOrd.getD i 0)).getD j 0
          inXL.getD v 0 = 0 ∧ p1.compId.getD (p1.mapV.getD v 0 - 1) 0 = cid) ∧
      (∀ e < rFin.1, ∃ cid < p1.numComps, ∃ k < rFin.2.2.1.getD cid 0,
        refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k = e) ∧
      (∀ c1 c2, c1 < p1.numComps → c2 < p1.numComps →
        ∀ k1 < rFin.2.2.1.getD c1 0, ∀ k2 < rFin.2.2.1.getD c2 0,
        refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD c1 0) k1 =
          refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD c2 0) k2 → c1 = c2 ∧ k1 = k2) at hInvFin
  obtain ⟨hfin_le, hfin_hL, hfin_cL, _, hfin_nL, hfin_xL, _, hfin_ch_lt, hfin_e_in, hfin_dec, hfin_mem, hfin_surj, hfin_disj⟩ :=
    hInvFin
  -- Define expIdxOf and ownerCid
  let expIdxOf : ℕ → ℕ := fun e => if h : e < rFin.1 then (hfin_e_in e h).choose else 0
  let ownerCid : ℕ → ℕ := fun e => if h : e < rFin.1 then (hfin_surj e h).choose else 0
  have hexpIdxOf_spec : ∀ e (he : e < rFin.1),
      expIdxOf e < nTot ∧ rFin.2.2.2.2.1.getD e 0 = p1.expOrd.getD (expIdxOf e) 0 := fun e he => by
    dsimp only [expIdxOf]; simp only [he, ↓reduceDIte]
    exact (hfin_e_in e he).choose_spec
  have howner_spec : ∀ e (he : e < rFin.1),
      ownerCid e < p1.numComps ∧ ∃ k < rFin.2.2.1.getD (ownerCid e) 0,
        refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD (ownerCid e) 0) k = e := fun e he => by
    dsimp only [ownerCid]; simp only [he, ↓reduceDIte]
    exact (hfin_surj e he).choose_spec
  -- Helper: bag-row membership matches `(C ∩ AT.bag t).Nonempty` for unblocked C
  have hunb_bag_iff : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
      ∀ t ∈ F,
        (∃ j < blL.getD (nid t) 0,
          let v := (flatRow bagFlat B (nid t)).getD j 0
          inXL.getD v 0 = 0 ∧ p1.compId.getD (p1.mapV.getD v 0 - 1) 0 = cid) ↔
        (C ∩ AT.bag t).Nonempty := by
    intro cid hcid C hC t htF
    have hlen : ((AT.bag t).sort (· ≤ ·)).length = (AT.bag t).card := Finset.length_sort _
    have hget : ∀ (j : ℕ) (hj : j < (AT.bag t).card),
        (encodeBagRow B (AT.bag t)).getD j 0 = ((AT.bag t).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) := fun j hj => by
      unfold encodeBagRow
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_replicate, hlen]; have := (hbl t).2; wr_omega),
        List.getElem_append_left (by rw [hlen]; exact hj)]
    rw [(hbl t).1, hbag t]
    constructor
    · rintro ⟨j, hj, hv0, hvc⟩
      wr_set v := (encodeBagRow B (AT.bag t)).getD j 0
      have hv_bag : v ∈ AT.bag t := by
        dsimp only [v]; rw [hget j hj]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hvVG : v ∈ VG := hAT.1.1 t hv_bag
      have hvX : v ∉ X := by
        intro hx; rw [hinX v (hVGn v hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
      have hvFX : v ∈ D.bags F \ X := Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, hv_bag⟩, hvX⟩
      have hpos := (p1.hmapV_pos_iff v (hVGn v hvVG)).mpr hvFX
      have hlt_v := (p1.hmapV_inv v (hVGn v hvVG) hpos).1
      rw [hcomp_get0 _ (by wr_omega)] at hvc
      exact ⟨v, Finset.mem_inter.mpr ⟨(p1.hunb_vert_iff cid hcid C hC v hvFX).mpr hvc, hv_bag⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨hvC, hv_bag⟩ := Finset.mem_inter.mp hv
      have hCmem := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hCmem
      have hcol : IsCollectedComp G VG D Tpref X C := by
        rcases Finset.mem_union.mp hCmem with hL | hR
        · obtain ⟨C', hC', hEq⟩ := Finset.mem_image.mp hL
          have : C' = C := RefGraftUnit.unblocked.inj hEq; subst this
          exact (mem_collectedComps_iff hAT.1 hpref hne hmin).mp (Finset.mem_filter.mp hC').1
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
      obtain ⟨hvVG, hvX⟩ := Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hAT.1 hpref hne hmin hvC)
      have hvFX : v ∈ D.bags F \ X := Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, hv_bag⟩, hvX⟩
      have hpos := (p1.hmapV_pos_iff v (hVGn v hvVG)).mpr hvFX
      have hlt_v := (p1.hmapV_inv v (hVGn v hvVG) hpos).1
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv_bag)
      have hj' : j < (AT.bag t).card := by rwa [hlen] at hj
      refine ⟨j, hj', ?_, ?_⟩
      · rw [hget j hj', hjv, hinX v (hVGn v hvVG), ite_eq_right_iff.mpr fun h => absurd h hvX]
      · rw [hget j hj', hjv, hcomp_get0 _ (by wr_omega)]
        exact (p1.hunb_vert_iff cid hcid C hC v hvFX).mp hvC
  have hunb_chain_iff : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
      ∀ t : V,
        (∃ k < rFin.2.2.1.getD cid 0,
          rFin.2.2.2.2.1.getD (refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k) 0 = nid t) ↔
        t ∈ F ∧ (C ∩ AT.bag t).Nonempty := by
    intro cid hcid C hC t
    constructor
    · rintro ⟨k, hk, hkeq⟩
      have he_lt := hfin_ch_lt cid hcid k hk
      obtain ⟨hi, hieq⟩ := hexpIdxOf_spec _ he_lt
      obtain ⟨t', ht'F, ht'_eq⟩ := hexp_in _ hi
      have htt' : t = t' := hinj (hkeq.symm.trans (hieq.trans ht'_eq))
      subst htt'
      refine ⟨ht'F, (hunb_bag_iff cid hcid C hC t ht'F).mp ?_⟩
      rw [← ht'_eq]
      exact (hfin_mem cid hcid _ hi).mp ⟨k, hk, hieq⟩
    · rintro ⟨htF, htC⟩
      obtain ⟨i, hi, hi_eq⟩ := hexp_surj t htF
      have hbag_ex := (hunb_bag_iff cid hcid C hC t htF).mpr htC
      rw [← hi_eq] at hbag_ex
      obtain ⟨k, hk, hkeq⟩ := (hfin_mem cid hcid i hi).mpr hbag_ex
      exact ⟨k, hk, hkeq.trans hi_eq⟩
  have hunb_pos : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C → 0 < rFin.2.2.1.getD cid 0 := by
    intro cid hcid C hC
    have hCmem := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hCmem
    have hunb : IsUnblocked G VG D Tpref X C := by
      rcases Finset.mem_union.mp hCmem with hL | hR
      · obtain ⟨C', hC', hEq⟩ := Finset.mem_image.mp hL
        have : C' = C := RefGraftUnit.unblocked.inj hEq; subst this
        exact (Finset.mem_filter.mp hC').2
      · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
    obtain ⟨v, hvC, hvE⟩ := hunb
    obtain ⟨t, htF, hvt⟩ := (D.mem_bags_iff).mp hvE
    obtain ⟨k, hk, _⟩ := (hunb_chain_iff cid hcid C hC t).mpr ⟨htF, v, Finset.mem_inter.mpr ⟨hvC, hvt⟩⟩
    wr_omega
  have hchain_strictDec : ∀ cid < p1.numComps, ∀ k₁ k₂, k₁ < k₂ → k₂ < rFin.2.2.1.getD cid 0 →
      expIdxOf (refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k₂) <
        expIdxOf (refGraftChainAt rFin.2.2.2.2.2 (rFin.2.1.getD cid 0) k₁) := by
    intro cid hcid k₁ k₂ hk12 hk2
    have he1 := hfin_ch_lt cid hcid k₁ (by wr_omega)
    have he2 := hfin_ch_lt cid hcid k₂ hk2
    obtain ⟨hi1, heq1⟩ := hexpIdxOf_spec _ he1
    obtain ⟨hi2, heq2⟩ := hexpIdxOf_spec _ he2
    exact hfin_dec cid hcid k₁ k₂ hk12 hk2 _ _ hi1 hi2 heq1 heq2
  -- Ancestor implies ≤ expIdx along expOrd
  have hanc_expIdx_le : ∀ {a b : V} (ia ib : ℕ), ia < nTot → ib < nTot →
      p1.expOrd.getD ia 0 = nid a → p1.expOrd.getD ib 0 = nid b →
      AT.tree.Ancestor a b → ia ≤ ib := by
    intro a b ia ib hia hib ha hb hanc
    suffices ∀ d, ∀ (y : V), AT.tree.depth y = d → ∀ iy < nTot,
        p1.expOrd.getD iy 0 = nid y → AT.tree.Ancestor a y → ia ≤ iy from
      this (AT.tree.depth b) b rfl ib hib hb hanc
    intro d; induction d with
    | zero =>
      intro y hy iy hiy hy_eq hanc_y
      have hyr := (AT.tree.depth_eq_zero_iff).mp hy
      have hay : a = y := AT.tree.ancestor_antisymm hanc_y (hyr ▸ AT.tree.root_ancestor a)
      subst hay
      exact le_of_eq (hexp_inj ia iy hia hiy (ha.trans hy_eq.symm))
    | succ d ih =>
      intro y hy iy hiy hy_eq hanc_y
      by_cases hay : a = y
      · subst hay; exact le_of_eq (hexp_inj ia iy hia hiy (ha.trans hy_eq.symm))
      · cases hpy : AT.tree.parent y with
        | none =>
          have hay' : a = y := AT.tree.ancestor_antisymm hanc_y (AT.tree.parent_eq_none_iff.mp hpy ▸ AT.tree.root_ancestor a)
          exact absurd hay' hay
        | some p =>
          have hyF : y ∈ F := by
            obtain ⟨y', hy'F, hy'_eq⟩ := hexp_in iy hiy
            have : y = y' := hinj (hy_eq.symm.trans hy'_eq); exact this ▸ hy'F
          have hpF : p ∈ F := AT.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X)
            hyF (AT.tree.ancestor_of_parent hpy)
          obtain ⟨ip, hip, hp_eq⟩ := hexp_surj p hpF
          have hia_ip : ia ≤ ip := ih p (by have := AT.tree.depth_eq_succ_of_parent hpy; wr_omega) ip hip hp_eq
            (AT.tree.ancestor_parent_of_ne hanc_y hay hpy)
          have hip_iy : ip < iy := p1.hexp_topDown ip iy hip hiy p y hp_eq hy_eq hpy
          wr_omega
  refine ⟨{
    nCN := rFin.1
    compHead := rFin.2.1
    compCount := rFin.2.2.1
    cnNode := rFin.2.2.2.2.1
    cnNext := rFin.2.2.2.2.2
    expIdxOf := expIdxOf
    ownerCid := ownerCid
    hnCN_le := hfin_le
    hhead_len := hfin_hL
    hcnt_len := hfin_cL
    hnode_len := hfin_nL
    hnext_len := hfin_xL
    hsum_cnt := hloop_props.2.2.2.2.2.2
    hchain_lt := hfin_ch_lt
    hchain_owner := fun cid hcid k hk => by
      have he_lt := hfin_ch_lt cid hcid k hk
      obtain ⟨hc_own, k', hk', heq⟩ := howner_spec _ he_lt
      exact (hfin_disj _ cid hc_own hcid k' hk' k hk heq).1
    hchain_expIdx_lt := hexpIdxOf_spec
    hchain_strictDec := hchain_strictDec
    hunb_chain_iff := hunb_chain_iff
    hunb_pos := hunb_pos
    hunb_last_home := fun cid hcid C hC => by
      have hCmem := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hCmem
      have hC_and : IsCollectedComp G VG D Tpref X C ∧ IsUnblocked G VG D Tpref X C := by
        rcases Finset.mem_union.mp hCmem with hL | hR
        · obtain ⟨C', hC', hEq⟩ := Finset.mem_image.mp hL
          have : C' = C := RefGraftUnit.unblocked.inj hEq; subst this
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC'
          exact ⟨(mem_collectedComps_iff hAT.1 hpref hne hmin).mp h1, h2⟩
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
      wr_set rH := homeBag G VG D Tpref X C
      have hhb := homeBag_spec hAT.1 hpref hne hmin hC_and.1
      have hrH_F : rH ∈ F := (Finset.mem_sdiff.mp (lemma_4_21 hAT.1 hpref hne hmin hC_and.1 hC_and.2 hhb).1).1
      have hrH_C : (C ∩ AT.bag rH).Nonempty := by
        rcases hhb with ⟨_, ⟨u, huC, _, huBag⟩, _⟩ | ⟨hblk, _, _⟩
        · exact ⟨u, Finset.mem_inter.mpr ⟨huC, huBag⟩⟩
        · obtain ⟨v, hvC, hvE⟩ := hC_and.2; exact absurd hvE (hblk v hvC)
      obtain ⟨kH, hkH, hkH_eq⟩ := (hunb_chain_iff cid hcid C hC rH).mpr ⟨hrH_F, hrH_C⟩
      have hpos := hunb_pos cid hcid C hC
      wr_set kLast := rFin.2.2.1.getD cid 0 - 1
      have hkLast_lt : kLast < rFin.2.2.1.getD cid 0 := by wr_omega
      by_cases heq_k : kH = kLast
      · rwa [← heq_k]
      · exfalso
        have hkH_lt : kH < kLast := by wr_omega
        have hdec := hchain_strictDec cid hcid kH kLast hkH_lt hkLast_lt
        have heH := hfin_ch_lt cid hcid kH hkH
        have heL := hfin_ch_lt cid hcid kLast hkLast_lt
        obtain ⟨hiH, hEqH⟩ := hexpIdxOf_spec _ heH
        obtain ⟨hiL, hEqL⟩ := hexpIdxOf_spec _ heL
        obtain ⟨tL, htLF, htL_eq⟩ := hexp_in _ hiL
        have htL_in : tL ∈ F ∧ (C ∩ AT.bag tL).Nonempty :=
          (hunb_chain_iff cid hcid C hC tL).mp ⟨kLast, hkLast_lt, hEqL.trans htL_eq⟩
        have htL_comp : tL ∈ compNodes G VG D Tpref X C := by
          simp only [compNodes, hC_and.2, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
          exact Or.inl htL_in
        have hanc := (compNodes_subtree_props hAT.1 hpref hne hmin hC_and.1).2.1 tL htL_comp
        have hle := hanc_expIdx_le _ _ hiH hiL (hEqH.symm.trans hkH_eq) htL_eq hanc
        wr_omega
    hblk_zero := fun cid hcid b hb => by
      by_contra hne0
      have hpos : 0 < rFin.2.2.1.getD cid 0 := by wr_omega
      have he_lt := hfin_ch_lt cid hcid 0 hpos
      obtain ⟨hi, hieq⟩ := hexpIdxOf_spec _ he_lt
      obtain ⟨j, hj, hv0, hvc⟩ := (hfin_mem cid hcid _ hi).mp ⟨0, hpos, hieq⟩
      obtain ⟨x, hxF, hx_eq⟩ := hexp_in _ hi
      rw [hx_eq, (hbl x).1] at hj
      rw [hx_eq, hbag x] at hv0 hvc
      have hlen : ((AT.bag x).sort (· ≤ ·)).length = (AT.bag x).card := Finset.length_sort _
      have hget : (encodeBagRow B (AT.bag x)).getD j 0 = ((AT.bag x).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) := by
        unfold encodeBagRow
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_replicate, hlen]; have := (hbl x).2; wr_omega),
          List.getElem_append_left (by rw [hlen]; exact hj)]
      wr_set v := (encodeBagRow B (AT.bag x)).getD j 0
      have hv_bag : v ∈ AT.bag x := by
        rw [hget]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hvVG : v ∈ VG := hAT.1.1 x hv_bag
      have hvX : v ∉ X := by
        intro hx; rw [hinX v (hVGn v hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
      have hvFX : v ∈ D.bags F \ X := Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨x, hxF, hv_bag⟩, hvX⟩
      have hpos_m := (p1.hmapV_pos_iff v (hVGn v hvVG)).mpr hvFX
      have hlt_v := (p1.hmapV_inv v (hVGn v hvVG) hpos_m).1
      rw [hcomp_get0 _ (by wr_omega)] at hvc
      exact (p1.hblk_only_self cid hcid b hb).1 _ hlt_v hvc
    howner_in_chain := howner_spec
  }, rfl, rfl, rfl, rfl, rfl⟩

end RefGraftCollectCNBridge

end MinorDecomp.Dyn
