module

public import MinorDecomp.Dyn.WramRefineGraftTree2e
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 3b-6 (Multi-Leaf Unary-Wrapped Weighted Tree Loop)

Word-RAM procedure `refGraftBuildWeightedTreesU` looping over all `ell < mX` and invoking
`refGraftBuildOneLeafTreeU` (`WramRefineGraftTree2e.lean`) whenever `leafCount[ell] > 0`,
realizing `refGraftBuildWeightedTreesModelU` (`WramRefineGraftBridge3g.lean`) in
`O(mX + numComps * (B + 1) + 1)` time with word bound free of total-weight `Q` overflow.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

private def refGraftRemLeafCountSumU (leafCount : List ℕ) (mX ell : ℕ) : ℕ :=
  ((List.range (mX - ell)).map fun j => leafCount.getD (ell + j) 0).sum

private lemma refGraftRemLeafCountSumU_step (leafCount : List ℕ) {mX ell : ℕ} (h : ell < mX) :
    refGraftRemLeafCountSumU leafCount mX ell =
      leafCount.getD ell 0 + refGraftRemLeafCountSumU leafCount mX (ell + 1) := by
  unfold refGraftRemLeafCountSumU
  have hsub : mX - ell = (mX - (ell + 1)) + 1 := by wr_omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
  simp only [Nat.add_zero]
  congr 1; congr 1
  apply List.map_congr_left
  intro j _; dsimp only [Function.comp_apply]; congr 1; wr_omega

private lemma refGraftBuildOneLeafModelU_invs_step
    {mX ell head k B localCap : ℕ} {leafNext unitWeight unitRoot : List ℕ}
    {st : RefGraftLeafBuildState}
    (hk : 0 < k) (hell : ell < mX) (hmX_nf : mX ≤ st.nextFree)
    (hcap_ell : st.nextFree + k ≤ localCap)
    (hbcL : LTree.ceilLog2 k + 1 ≤ st.bCount.length)
    (hboL : LTree.ceilLog2 k + 1 ≤ st.bOff.length)
    (hbuL : LTree.ceilLog2 k + 1 ≤ st.bCur.length)
    (hbiL : k ≤ st.bItems.length)
    (hparL : st.locPar.length = localCap) (hleftL : st.locLeft.length = localCap)
    (hrightL : st.locRight.length = localCap) (hblL : st.locBL.length = localCap)
    (hbagL : st.locBag.length = localCap * B)
    (hbl_ok : ∀ j < mX, st.locBL.getD j 0 ≤ B)
    (hdom : ∀ cid ∈ refGraftWalkLeaf leafNext head k, unitRoot.getD cid 0 < localCap)
    (hitems : ∀ x ∈ st.bItems, x < localCap) :
    let st' := refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot st
    st'.nextFree = st.nextFree + k ∧
    st'.bCount.length = st.bCount.length ∧
    st'.bOff.length = st.bOff.length ∧
    st'.bCur.length = st.bCur.length ∧
    st'.bItems.length = st.bItems.length ∧
    st'.bRoots.length = st.bRoots.length ∧
    st'.locPar.length = localCap ∧
    st'.locLeft.length = localCap ∧
    st'.locRight.length = localCap ∧
    st'.locBL.length = localCap ∧
    st'.locBag.length = localCap * B ∧
    (∀ j < mX, st'.locBL.getD j 0 ≤ B) ∧
    (∀ j, ell + 1 ≤ j → j < mX → st'.locLeft.getD j localCap = st.locLeft.getD j localCap) ∧
    (∀ x ∈ st'.bItems, x < localCap) := by
  have hL1 := refGraftBuildOneLeafModel_lengths (ell := ell) (head := head)
    (k := k) (B := B) (localCap := localCap) (leafNext := leafNext)
    (unitWeight := unitWeight) (unitRoot := unitRoot) (st := st)
    hk hbcL hboL hbuL hbiL (hbl_ok ell hell) hbagL (by wr_omega) (by wr_omega)
  dsimp only at hL1
  obtain ⟨st1, hst1⟩ : ∃ v, v = refGraftBuildOneLeafModel ell head k B localCap
      leafNext unitWeight unitRoot st := ⟨_, rfl⟩
  rw [← hst1] at hL1
  wr_set uExtra := st.nextFree + (k - 1)
  have hsrcL : (flatRow st.locBag B ell).length = B := flatRow_length hbagL (by wr_omega)
  have hdstUL : ((st1.locBag.drop (uExtra * B)).take B).length = B :=
    flatRow_length hL1.2.2.2.2.2.2.2.2.2.2 (by wr_omega)
  have hfillUL := refGraftFillBagsModel_lengths (st.locBL.getD ell 0) uExtra 1 B
    (flatRow st.locBag B ell) st1.locBL ((st1.locBag.drop (uExtra * B)).take B)
    (hbl_ok ell hell) hsrcL (by simpa using hdstUL) 1 le_rfl
  have hbl1L : st1.locBL.length = localCap := by rw [hL1.2.2.2.2.2.2.2.2.2.1, hblL]
  have hleft1L : st1.locLeft.length = localCap := by rw [hL1.2.2.2.2.2.2.2.1, hleftL]
  have hbl_next : ∀ j < mX,
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot st).locBL.getD j 0 ≤ B := by
    intro j hj
    dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1]
    have hgetU := refGraftFillBagsModel_get_bl (bl := st.locBL.getD ell 0)
      (base := uExtra) (nInt := 1) (B := B)
      (srcRow := flatRow st.locBag B ell) (locBL0 := st1.locBL)
      (dstBag0 := (st1.locBag.drop (uExtra * B)).take B)
      (by rw [hbl1L]; wr_omega) 1 le_rfl j (by rw [hbl1L]; wr_omega)
    rw [hgetU, ite_eq_right_iff.mpr (by wr_omega), hst1]
    dsimp only [refGraftBuildOneLeafModel]
    split_ifs with h1k
    · have hget1 := refGraftFillBagsModel_get_bl (bl := st.locBL.getD ell 0)
        (base := st.nextFree) (nInt := k - 1) (B := B)
        (srcRow := flatRow st.locBag B ell) (locBL0 := st.locBL)
        (dstBag0 := (st.locBag.drop (st.nextFree * B)).take ((k - 1) * B))
        (by rw [hblL]; wr_omega) (k - 1) le_rfl j (by rw [hblL]; wr_omega)
      rw [hget1, ite_eq_right_iff.mpr (by wr_omega)]
      exact hbl_ok j hj
    · exact hbl_ok j hj
  have hleft_next : ∀ j, ell + 1 ≤ j → j < mX →
      (refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot st).locLeft.getD j localCap =
      st.locLeft.getD j localCap := by
    intro j hj1 hj2
    dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1]
    have hj_lt_cap : j < localCap := by wr_omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hleft1L]; exact hj_lt_cap),
      List.getElem_set_ne (by wr_omega : ell ≠ j),
      List.getElem_set_ne (by wr_omega : uExtra ≠ j),
      ← List.getD_eq_getElem _ localCap (by rw [hleft1L]; exact hj_lt_cap), hst1]
    dsimp only [refGraftBuildOneLeafModel]
    obtain ⟨bktRes, hbkt⟩ : ∃ v, v = refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
        st.bCount st.bOff st.bCur st.bItems := ⟨_, rfl⟩
    rw [← hbkt]
    obtain ⟨btRes, hbt⟩ : ∃ v, v = refGraftBuildBucketTreesModel localCap bktRes.2.2.1 bktRes.2.2.2.1
        bktRes.2.2.2.2.2 (bktRes.1 + 1)
        (0, st.nextFree, st.bRoots, st.locPar, st.locLeft, st.locRight) := ⟨_, rfl⟩
    rw [← hbt]
    obtain ⟨spRes, hsp⟩ : ∃ v, v = refGraftJoinSpineModel btRes.1 (st.nextFree + (k - btRes.1))
        localCap btRes.2.2.1 btRes.2.2.2.1 btRes.2.2.2.2.1 btRes.2.2.2.2.2 := ⟨_, rfl⟩
    rw [← hsp]
    have hbtP := refGraftBuildBucketTreesModel_props localCap bktRes.2.2.1 bktRes.2.2.2.1
      bktRes.2.2.2.2.2 st.nextFree st.bRoots st.locPar st.locLeft st.locRight (bktRes.1 + 1)
    dsimp only at hbtP; rw [← hbt] at hbtP
    have hspL := refGraftJoinSpineModel_lengths btRes.1 (st.nextFree + (k - btRes.1)) localCap
      btRes.2.2.1 btRes.2.2.2.1 btRes.2.2.2.2.1 btRes.2.2.2.2.2
    dsimp only at hspL; rw [← hsp] at hspL
    have hl2L : spRes.2.2.1.length = localCap := by rw [hspL.2.1, hbtP.2.2.2.2.2.1, hleftL]
    have hsp_j : spRes.2.2.1.getD j localCap = st.locLeft.getD j localCap := by
      rw [hsp, refGraftJoinSpineModel_left_lt _ _ _ _ _ _ _ j (by wr_omega) localCap,
        hbt, refGraftBuildBucketTreesModel_left_lt _ _ _ _ _ _ _ _ _ _ j (by wr_omega) localCap]
    split_ifs
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl2L]; exact hj_lt_cap),
        List.getElem_set_ne (by wr_omega : ell ≠ j),
        ← List.getD_eq_getElem _ localCap (by rw [hl2L]; exact hj_lt_cap), hsp_j]
    · exact hsp_j
  have hitems_next : ∀ x ∈ (refGraftBuildOneLeafModelU ell head k B localCap
        leafNext unitWeight unitRoot st).bItems, x < localCap := by
    intro x hx
    dsimp only [refGraftBuildOneLeafModelU, refGraftBuildOneLeafModel, refGraftBucketOneLeafModel] at hx
    have hmem_sc : ∀ i ≤ k, ∀ y ∈ (refGraftBucketScatterModel k
        ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
        leafNext unitWeight unitRoot head
        (refGraftBucketPrefixModel
          (refGraftBucketCountModel k
            ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
            leafNext unitWeight head
            (List.replicate (LTree.ceilLog2 k + 1) 0 ++ st.bCount.drop (LTree.ceilLog2 k + 1)) k).2
          (LTree.ceilLog2 k + 1) (0, st.bOff, st.bCur)).2.2 st.bItems i).2.2,
        y < localCap := by
      intro i hi
      induction i with
      | zero => exact hitems
      | succ i ihi =>
        intro y hy
        dsimp only [refGraftBucketScatterModel] at hy
        rcases mem_of_mem_set_u hy with hpre | rfl
        · exact ihi (by wr_omega) y hpre
        · rw [refGraftBucketScatterModel_cur]
          have hcur_eq := refGraftSumWalkModel_cur_eq leafNext unitWeight head k i hi
          have hcur_mem : (refGraftSumWalkModel leafNext unitWeight head i).2 ∈
              refGraftWalkLeaf leafNext head k := by
            rw [hcur_eq, List.getD_eq_getElem (refGraftWalkLeaf leafNext head k) 0
              (by rw [refGraftWalkLeaf_length]; exact hi)]
            exact List.getElem_mem _
          exact hdom _ hcur_mem
    exact hmem_sc k le_rfl x hx
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbl_next, hleft_next, hitems_next⟩
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hL1.2.1]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hL1.2.2.1]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hL1.2.2.2.1]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hL1.2.2.2.2.1]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hL1.2.2.2.2.2.1]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, List.length_set, List.length_set, hL1.2.2.2.2.2.2.1, hparL]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, List.length_set, List.length_set, hleft1L]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hL1.2.2.2.2.2.2.2.2.1, hrightL]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1, hfillUL.1, hbl1L]
  · dsimp only [refGraftBuildOneLeafModelU]; rw [← hst1]
    exact refGraftReplaceBagBlock_length hL1.2.2.2.2.2.2.2.2.2.2 (by wr_omega) (by simpa using hfillUL.2)

private lemma refGraftBuildWeightedTreesModelU_invs
    {mX B localCap : ℕ} {leafHead leafCount leafNext unitWeight unitRoot : List ℕ}
    {st0 : RefGraftLeafBuildState}
    (hmX_nf : mX ≤ st0.nextFree)
    (hcap : st0.nextFree + refGraftLeafCountSum leafCount mX ≤ localCap)
    (hparL : st0.locPar.length = localCap) (hleftL : st0.locLeft.length = localCap)
    (hrightL : st0.locRight.length = localCap) (hblL : st0.locBL.length = localCap)
    (hbagL : st0.locBag.length = localCap * B)
    (hbl_ok : ∀ ell < mX, st0.locBL.getD ell 0 ≤ B)
    (hbcL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bCount.length)
    (hboL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bOff.length)
    (hbuL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bCur.length)
    (hbiL : ∀ ell < mX, 0 < leafCount.getD ell 0 → leafCount.getD ell 0 ≤ st0.bItems.length)
    (hdom : ∀ ell < mX, 0 < leafCount.getD ell 0 →
      ∀ cid ∈ refGraftWalkLeaf leafNext (leafHead.getD ell 0) (leafCount.getD ell 0),
        unitRoot.getD cid 0 < localCap)
    (hitems0 : ∀ x ∈ st0.bItems, x < localCap) :
    ∀ ell ≤ mX,
      let st := refGraftBuildWeightedTreesModelU B localCap
        leafHead leafCount leafNext unitWeight unitRoot ell st0
      st.nextFree = st0.nextFree + refGraftLeafCountSum leafCount ell ∧
      st.bCount.length = st0.bCount.length ∧
      st.bOff.length = st0.bOff.length ∧
      st.bCur.length = st0.bCur.length ∧
      st.bItems.length = st0.bItems.length ∧
      st.bRoots.length = st0.bRoots.length ∧
      st.locPar.length = localCap ∧
      st.locLeft.length = localCap ∧
      st.locRight.length = localCap ∧
      st.locBL.length = localCap ∧
      st.locBag.length = localCap * B ∧
      (∀ j < mX, st.locBL.getD j 0 ≤ B) ∧
      (∀ j, ell ≤ j → j < mX → st.locLeft.getD j localCap = st0.locLeft.getD j localCap) ∧
      (∀ x ∈ st.bItems, x < localCap) := by
  have hsum_mono : ∀ {a b : ℕ}, a ≤ b →
      refGraftLeafCountSum leafCount a ≤ refGraftLeafCountSum leafCount b := by
    intro a b hab
    induction b with
    | zero => have ha0 : a = 0 := (by wr_omega); subst ha0; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · unfold refGraftLeafCountSum
        rw [List.range_succ, List.map_append, List.sum_append]
        have := ih (by wr_omega); unfold refGraftLeafCountSum at this; wr_omega
  intro ell hell
  induction ell with
  | zero =>
    refine ⟨by simp [refGraftBuildWeightedTreesModelU, refGraftLeafCountSum],
      rfl, rfl, rfl, rfl, rfl, hparL, hleftL, hrightL, hblL, hbagL, hbl_ok,
      fun _ _ _ => rfl, hitems0⟩
  | succ ell ih =>
    have hprev := ih (by wr_omega)
    obtain ⟨st, hst⟩ : ∃ v, v = refGraftBuildWeightedTreesModelU B localCap
        leafHead leafCount leafNext unitWeight unitRoot ell st0 := ⟨_, rfl⟩
    rw [← hst] at hprev
    wr_set k := leafCount.getD ell 0
    have hsum_step : refGraftLeafCountSum leafCount (ell + 1) =
        refGraftLeafCountSum leafCount ell + k := by
      unfold refGraftLeafCountSum
      rw [List.range_succ, List.map_append, List.sum_append]; simp [k]
    dsimp only [refGraftBuildWeightedTreesModelU]
    rw [← hst]
    split_ifs with hk
    · have hsum_le := hsum_mono hell
      have hnf_ge : mX ≤ st.nextFree := by wr_omega
      have hcap_ell : st.nextFree + k ≤ localCap := by wr_omega
      have hstep := refGraftBuildOneLeafModelU_invs_step (mX := mX) (ell := ell)
        (head := leafHead.getD ell 0) (k := k) (B := B) (localCap := localCap)
        (leafNext := leafNext) (unitWeight := unitWeight) (unitRoot := unitRoot) (st := st)
        hk hell hnf_ge hcap_ell
        (by rw [hprev.2.1]; exact hbcL ell hell hk)
        (by rw [hprev.2.2.1]; exact hboL ell hell hk)
        (by rw [hprev.2.2.2.1]; exact hbuL ell hell hk)
        (by rw [hprev.2.2.2.2.1]; exact hbiL ell hell hk)
        hprev.2.2.2.2.2.2.1 hprev.2.2.2.2.2.2.2.1 hprev.2.2.2.2.2.2.2.2.1
        hprev.2.2.2.2.2.2.2.2.2.1 hprev.2.2.2.2.2.2.2.2.2.2.1
        hprev.2.2.2.2.2.2.2.2.2.2.2.1 (hdom ell hell hk)
        hprev.2.2.2.2.2.2.2.2.2.2.2.2.2
      dsimp only at hstep
      refine ⟨by rw [hstep.1, hprev.1, hsum_step, Nat.add_assoc],
        hstep.2.1.trans hprev.2.1, hstep.2.2.1.trans hprev.2.2.1,
        hstep.2.2.2.1.trans hprev.2.2.2.1, hstep.2.2.2.2.1.trans hprev.2.2.2.2.1,
        hstep.2.2.2.2.2.1.trans hprev.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.2.2.2.2.2.1,
        fun j hj1 hj2 => (hstep.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj1 hj2).trans
          (hprev.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by wr_omega) hj2),
        hstep.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hk0 : k = 0 := by wr_omega
      refine ⟨by rw [hprev.1, hsum_step, hk0, Nat.add_zero],
        hprev.2.1, hprev.2.2.1, hprev.2.2.2.1, hprev.2.2.2.2.1, hprev.2.2.2.2.2.1,
        hprev.2.2.2.2.2.2.1, hprev.2.2.2.2.2.2.2.1, hprev.2.2.2.2.2.2.2.2.1,
        hprev.2.2.2.2.2.2.2.2.2.1, hprev.2.2.2.2.2.2.2.2.2.2.1,
        hprev.2.2.2.2.2.2.2.2.2.2.2.1,
        fun j hj1 hj2 => hprev.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by wr_omega) hj2,
        hprev.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Outer loop building unary-wrapped weighted binary trees for every leaf `ell < mX` with
`leafCount[ell] > 0` in `O(mX + numComps * (B + 1) + 1)` total time. Returns final `nextFree`. -/
wram_def refGraftBuildWeightedTreesU (oneLeafP : ℕ)
    (mX, nextFree, B, localCap, cap,
     pLeafHead, pLeafCount,
     pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
     pBCount, pBOff, pBCur, pBItems, pBRoots,
     pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag) {
  ell := 0
  while ell < mX {
    k := mem[pLeafCount + ell]
    if 0 < k {
      head := mem[pLeafHead + ell]
      nextFree := oneLeafP(ell, head, k, nextFree, B, localCap, cap,
        pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
        pBCount, pBOff, pBCur, pBItems, pBRoots,
        pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag)
    } else {
      nextFree := nextFree
    }
    ell := ell + 1
  }
  return nextFree
}

structure RefGraftBuildWeightedUIn where
  mX : ℕ
  B : ℕ
  localCap : ℕ
  cap : ℕ
  leafHead : List ℕ
  leafCount : List ℕ
  leafNext : List ℕ
  unitWeight : List ℕ
  unitRoot : List ℕ
  logTbl : List ℕ
  out3 : List ℕ
  st0 : RefGraftLeafBuildState

irreducible_def RefGraftBuildWeightedUValid (ws : ℕ) (d : RefGraftBuildWeightedUIn) : Prop :=
  1 ≤ d.cap ∧
  d.leafHead.length = d.mX ∧
  d.leafCount.length = d.mX ∧
  d.leafNext.length = d.unitWeight.length ∧
  d.unitRoot.length = d.leafNext.length ∧
  (∀ q < d.logTbl.length, d.logTbl.getD q 0 = Nat.log 2 q) ∧
  d.out3.length = 3 ∧
  d.mX ≤ d.st0.nextFree ∧
  d.st0.nextFree + refGraftLeafCountSum d.leafCount d.mX ≤ d.localCap ∧
  d.st0.locPar.length = d.localCap ∧
  d.st0.locLeft.length = d.localCap ∧
  d.st0.locRight.length = d.localCap ∧
  d.st0.locBL.length = d.localCap ∧
  d.st0.locBag.length = d.localCap * d.B ∧
  (∀ ell < d.mX, d.st0.locBL.getD ell 0 ≤ d.B) ∧
  (∀ x ∈ d.st0.bItems, x < d.localCap) ∧
  (∀ ell < d.mX, 0 < d.leafCount.getD ell 0 →
    let k := d.leafCount.getD ell 0
    d.st0.locLeft.getD ell d.localCap = d.localCap ∧
    2 ^ LTree.ceilLog2 k ≤ d.logTbl.length ∧
    LTree.ceilLog2 k + 1 ≤ d.st0.bCount.length ∧
    LTree.ceilLog2 k + 1 ≤ d.st0.bOff.length ∧
    LTree.ceilLog2 k + 1 ≤ d.st0.bCur.length ∧
    k ≤ d.st0.bItems.length ∧
    LTree.ceilLog2 k + 1 ≤ d.st0.bRoots.length ∧
    (∀ cid ∈ refGraftWalkLeaf d.leafNext (d.leafHead.getD ell 0) k,
      cid < d.leafNext.length ∧ 1 ≤ d.unitWeight.getD cid 0 ∧
      d.unitWeight.getD cid 0 ≤ d.cap ∧ d.unitRoot.getD cid 0 < d.localCap) ∧
    3 * d.cap + 2 ^ LTree.ceilLog2 k + 3 * d.localCap + d.localCap * d.B +
      d.st0.bItems.length + 2 * k + d.B + 96 < 2 ^ ws) ∧
  d.mX + d.localCap + d.cap + 32 < 2 ^ ws

def refGraftBuildWeightedTreesUSpec (ws : ℕ) : Spec RefGraftBuildWeightedUIn where
  pre := fun d args =>
    ⨆ (pLeafHead : ℕ) (pLeafCount : ℕ)
      (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ) (pOut3 : ℕ)
      (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ),
      ⌜args = [d.mX, d.st0.nextFree, d.B, d.localCap, d.cap,
          pLeafHead, pLeafCount,
          pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
          pBCount, pBOff, pBCur, pBItems, pBRoots,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag] ∧
        RefGraftBuildWeightedUValid ws d⌝ *
      Assn.list pLeafHead d.leafHead * Assn.list pLeafCount d.leafCount *
      RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
        d.leafNext d.unitWeight d.unitRoot d.logTbl *
      Assn.list pOut3 d.out3 *
      RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots
        d.st0.bCount d.st0.bOff d.st0.bCur d.st0.bItems d.st0.bRoots *
      RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.st0.locPar d.st0.locLeft d.st0.locRight d.st0.locBL d.st0.locBag
  post := fun d args o =>
    ⨆ (pLeafHead : ℕ) (pLeafCount : ℕ)
      (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ) (pOut3 : ℕ)
      (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ)
      (out3' : List ℕ),
      let stF := refGraftBuildWeightedTreesModelU d.B d.localCap
        d.leafHead d.leafCount d.leafNext d.unitWeight d.unitRoot d.mX d.st0
      ⌜args = [d.mX, d.st0.nextFree, d.B, d.localCap, d.cap,
          pLeafHead, pLeafCount,
          pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
          pBCount, pBOff, pBCur, pBItems, pBRoots,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag] ∧
        o = stF.nextFree ∧ out3'.length = 3⌝ *
      Assn.list pLeafHead d.leafHead * Assn.list pLeafCount d.leafCount *
      RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
        d.leafNext d.unitWeight d.unitRoot d.logTbl *
      Assn.list pOut3 out3' *
      RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots
        stF.bCount stF.bOff stF.bCur stF.bItems stF.bRoots *
      RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        stF.locPar stF.locLeft stF.locRight stF.locBL stF.locBag

private irreducible_def RefGraftBuildWeightedUInv (d : RefGraftBuildWeightedUIn)
    (ell : ℕ) (st : RefGraftLeafBuildState) (out3Cur : List ℕ) : Prop :=
  ell ≤ d.mX ∧
  out3Cur.length = 3 ∧
  st = refGraftBuildWeightedTreesModelU d.B d.localCap
    d.leafHead d.leafCount d.leafNext d.unitWeight d.unitRoot ell d.st0

set_option maxHeartbeats 800000 in
theorem refGraftBuildWeightedTreesU_meets {ws : ℕ} {prog : Program} {f oneLeafP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildWeightedTreesU oneLeafP))
    (hone : Meets ws prog oneLeafP
      ((refGraftBuildOneLeafTreeUSpec ws).withCost fun d _ =>
        d.k * (35 * d.B + 950) + 800)) :
    Meets ws prog f ((refGraftBuildWeightedTreesUSpec ws).withCost fun d _ =>
      refGraftLeafCountSum d.leafCount d.mX * (35 * d.B + 1850) + 60 * d.mX + 35) := by
  sep_enter d with hvalid
  rw [RefGraftBuildWeightedUValid_def] at hvalid
  rcases hvalid with ⟨hcap1, hlhL, hlcL, hlen1, hlen2, hlogSpec, houtL, hmX_nf, hcap,
    hparL, hleftL, hrightL, hblL, hbagL, hbl_ok, hitems0, hperLeaf, hws⟩
  sep_words
  have hpH_end : 0 < d.leafHead.length → pLeafHead + d.leafHead.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpC_end : 0 < d.leafCount.length → pLeafCount + d.leafCount.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hsum_mono : ∀ {a b : ℕ}, a ≤ b →
      refGraftLeafCountSum d.leafCount a ≤ refGraftLeafCountSum d.leafCount b := by
    intro a b hab
    induction b with
    | zero => have ha0 : a = 0 := (by wr_omega); subst ha0; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · unfold refGraftLeafCountSum
        rw [List.range_succ, List.map_append, List.sum_append]
        have := ih (by wr_omega); unfold refGraftLeafCountSum at this; wr_omega
  sep_step -- ell := 0
  sep_while (fun st : ℕ × RefGraftLeafBuildState × List ℕ × ℕ × ℕ =>
    (⟨[d.mX, st.2.1.nextFree, d.B, d.localCap, d.cap,
       pLeafHead, pLeafCount,
       pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
       pBCount, pBOff, pBCur, pBItems, pBRoots,
       pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
       st.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftBuildWeightedUInv d st.1 st.2.1 st.2.2.1,
      refGraftRemLeafCountSumU d.leafCount d.mX st.1 * (35 * d.B + 1850) +
        60 * (d.mX - st.1) + 12,
      [Assn.list pLeafHead d.leafHead, Assn.list pLeafCount d.leafCount,
       RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
         d.leafNext d.unitWeight d.unitRoot d.logTbl,
       Assn.list pOut3 st.2.2.1,
       RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots
         st.2.1.bCount st.2.1.bOff st.2.1.bCur st.2.1.bItems st.2.1.bRoots,
       RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
         st.2.1.locPar st.2.1.locLeft st.2.1.locRight st.2.1.locBL st.2.1.locBag]⟩ : SInv))
    (fun st => d.mX - st.1)
    from (0, d.st0, d.out3, 0, 0)
    with ⟨ell, stCur, out3Cur, k0, hd0⟩
  · rw [RefGraftBuildWeightedUInv_def] at hinv
    rcases hinv with ⟨hell_le, hout3L, hst_eq⟩
    have hell_lt : ell < d.mX := by wr_omega
    have hInvs := refGraftBuildWeightedTreesModelU_invs (unitWeight := d.unitWeight) hmX_nf hcap
      hparL hleftL hrightL hblL hbagL hbl_ok
      (fun e he hk => (hperLeaf e he hk).2.2.1)
      (fun e he hk => (hperLeaf e he hk).2.2.2.1)
      (fun e he hk => (hperLeaf e he hk).2.2.2.2.1)
      (fun e he hk => (hperLeaf e he hk).2.2.2.2.2.1)
      (fun e he hk cid hcid => ((hperLeaf e he hk).2.2.2.2.2.2.2.1 cid hcid).2.2.2)
      hitems0 ell hell_le
    rw [← hst_eq] at hInvs
    wr_set kVal := d.leafCount[ell]'(by wr_omega)
    have hk_get : d.leafCount.getD ell 0 = kVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hrem_step := refGraftRemLeafCountSumU_step d.leafCount hell_lt
    rw [hk_get] at hrem_step
    have hpC_e : pLeafCount + ell < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- k := mem[pLeafCount + ell]
    have hk1 : k = kVal := hk; subst hk1
    sep_step -- if 0 < k
    · have hk_pos : 0 < kVal := by wr_omega
      have hpl := hperLeaf ell hell_lt (by rw [hk_get]; exact hk_pos)
      dsimp only at hpl
      rw [hk_get] at hpl
      wr_set headVal := d.leafHead[ell]'(by wr_omega)
      have hhd_get : d.leafHead.getD ell 0 = headVal := List.getD_eq_getElem _ _ (by wr_omega)
      have hpH_e : pLeafHead + ell < 2 ^ ws := by have := hpH_end (by wr_omega); wr_omega
      have hsum_ell1 : refGraftLeafCountSum d.leafCount (ell + 1) ≤
          refGraftLeafCountSum d.leafCount d.mX := hsum_mono hell_lt
      unfold refGraftLeafCountSum at hsum_ell1
      rw [List.range_succ, List.map_append, List.sum_append] at hsum_ell1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hk_get] at hsum_ell1
      have hcap_ell : stCur.nextFree + kVal ≤ d.localCap := by
        have h1 := hInvs.1
        have h2 := hcap
        unfold refGraftLeafCountSum at h1 h2; wr_omega
      have hleaf_cur : stCur.locLeft.getD ell d.localCap = d.localCap := by
        rw [hInvs.2.2.2.2.2.2.2.2.2.2.2.2.1 ell le_rfl hell_lt]; exact hpl.1
      have hone_valid : RefGraftOneLeafTreeUValid ws
          ⟨ell, headVal, kVal, d.B, d.localCap, d.cap, d.leafNext, d.unitWeight,
            d.unitRoot, d.logTbl, out3Cur, stCur⟩ := by
        rw [RefGraftOneLeafTreeUValid_def]; dsimp only
        refine ⟨hk_pos, hcap1, hlen1, hlen2, hpl.2.1, hlogSpec, hout3L,
          by rw [hInvs.2.1]; exact hpl.2.2.1,
          by rw [hInvs.2.2.1]; exact hpl.2.2.2.1,
          by rw [hInvs.2.2.2.1]; exact hpl.2.2.2.2.1,
          by rw [hInvs.2.2.2.2.1]; exact hpl.2.2.2.2.2.1,
          by rw [hInvs.2.2.2.2.2.1]; exact hpl.2.2.2.2.2.2.1,
          hInvs.2.2.2.2.2.2.1, hInvs.2.2.2.2.2.2.2.1,
          hInvs.2.2.2.2.2.2.2.2.1, hInvs.2.2.2.2.2.2.2.2.2.1,
          hInvs.2.2.2.2.2.2.2.2.2.2.1, by wr_omega, hleaf_cur, hcap_ell,
          hInvs.2.2.2.2.2.2.2.2.2.2.2.1 ell hell_lt,
          by rw [← hhd_get]; exact hpl.2.2.2.2.2.2.2.1,
          hInvs.2.2.2.2.2.2.2.2.2.2.2.2.2,
          by rw [hInvs.2.2.2.2.1]; exact hpl.2.2.2.2.2.2.2.2⟩
      sep_step -- seq_assoc
      sep_step -- head := mem[pLeafHead + ell]
      sep_step from ((⟨ell, headVal, kVal, d.B, d.localCap, d.cap, d.leafNext, d.unitWeight,
        d.unitRoot, d.logTbl, out3Cur, stCur⟩ : RefGraftOneLeafTreeUIn))
      have hinv' : RefGraftBuildWeightedUInv d (ell + 1)
          (refGraftBuildOneLeafModelU ell headVal kVal d.B d.localCap
            d.leafNext d.unitWeight d.unitRoot stCur) out3' := by
        rw [RefGraftBuildWeightedUInv_def]
        refine ⟨by wr_omega, by assumption, ?_⟩
        dsimp only [refGraftBuildWeightedTreesModelU]
        rw [← hst_eq, hk_get, ite_eq_left_iff.mpr fun h => absurd hk_pos h, hhd_get]
      sep_step -- ell := ell + 1
      · rw [hrem_step]; push_cast
        have h1 : ((kVal : ℤ) + (refGraftRemLeafCountSumU d.leafCount d.mX (ell + 1) : ℤ)) *
            (35 * (d.B : ℤ) + 1850) =
            (kVal : ℤ) * (35 * (d.B : ℤ) + 950) + 900 * (kVal : ℤ) +
            (refGraftRemLeafCountSumU d.leafCount d.mX (ell + 1) : ℤ) * (35 * (d.B : ℤ) + 1850) := by ring
        wr_omega
    · have hk0 : kVal = 0 := by wr_omega
      sep_step -- nextFree := nextFree
      have hinv' : RefGraftBuildWeightedUInv d (ell + 1) stCur out3Cur := by
        rw [RefGraftBuildWeightedUInv_def]
        refine ⟨by wr_omega, hout3L, ?_⟩
        dsimp only [refGraftBuildWeightedTreesModelU]
        rw [← hst_eq, hk_get, ite_eq_right_iff.mpr fun h => by wr_omega]
      sep_step -- ell := ell + 1
      · rw [hrem_step, hk0, Nat.zero_add]; wr_omega
  · rw [RefGraftBuildWeightedUInv_def] at hinv
    rcases hinv with ⟨hell_le, hout3L, hst_eq⟩
    have hell_eq : ell = d.mX := by wr_omega
    subst ell; subst hst_eq
    sep_step -- return nextFree
  · have h0 : refGraftRemLeafCountSumU d.leafCount d.mX 0 = refGraftLeafCountSum d.leafCount d.mX := by
      simp [refGraftRemLeafCountSumU, refGraftLeafCountSum]
    rw [h0]; push_cast; wr_omega
  · rw [RefGraftBuildWeightedUInv_def]; exact ⟨Nat.zero_le _, houtL, rfl⟩

end

end MinorDecomp.Dyn
