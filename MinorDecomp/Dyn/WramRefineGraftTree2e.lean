module

public import MinorDecomp.Dyn.WramRefineGraftTree2d
public import MinorDecomp.Dyn.WramRefineGraftBridge3g
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 3b-5 (Single-Leaf Unary-Wrapped Weighted Tree)

Word-RAM procedure `refGraftBuildOneLeafTreeU` realizing `refGraftBuildOneLeafModelU`
(`WramRefineGraftBridge3g.lean`) using the overflow-free scaled bucketing subroutine
`refGraftBucketOneLeafScaled` (`WramRefineGraftTree2d.lean`): builds the capped-bucket weighted
binary tree for one leaf `ell < mX` with `k ≥ 1` components, allocates the unary wrapper node
`uExtra = nextFree + (k - 1)` between `ell` and `root`, fills all `k` fresh internal bags
(`nextFree .. nextFree + k - 1`) with `locBag[ell]`, and returns `nextFree + k` in
`O(k * (B + 1) + 1)` time.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### Helper Frame Lemmas for `locLeft` and `locBag` -/

lemma ltBalStep_left_lt_base (leaves : List ℕ) (base n : ℕ)
    (parL leftL rightL : List ℕ) (t : ℕ) :
    ∀ u < base, ∀ d, (ltBalStep leaves base n parL leftL rightL t).2.1.getD u d = leftL.getD u d := by
  induction t with
  | zero => intro u _ d; rfl
  | succ t ih =>
    intro u hu d
    dsimp only [ltBalStep]
    wr_set lPrev := (ltBalStep leaves base n parL leftL rightL t).2.1
    by_cases hlt : u < lPrev.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlt),
        List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ hlt]
      exact ih u hu d
    · calc (lPrev.set (base + t) _).getD u d = d :=
            List.getD_eq_default _ _ (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)
        _ = lPrev.getD u d := (List.getD_eq_default lPrev d (Nat.le_of_not_lt hlt)).symm
        _ = leftL.getD u d := ih u hu d

lemma refGraftBuildBucketTreesModel_left_lt (localCap : ℕ) (bCount bOff bItems : List ℕ)
    (nextFree0 : ℕ) (bRoots0 par0 left0 right0 : List ℕ) (b : ℕ) :
    ∀ u < nextFree0, ∀ d,
      (refGraftBuildBucketTreesModel localCap bCount bOff bItems b
        (0, nextFree0, bRoots0, par0, left0, right0)).2.2.2.2.1.getD u d = left0.getD u d := by
  induction b with
  | zero => intro u _ d; rfl
  | succ b ih =>
    intro u hu d
    have hnf_ge : nextFree0 ≤ (refGraftBuildBucketTreesModel localCap bCount bOff bItems b
        (0, nextFree0, bRoots0, par0, left0, right0)).2.1 :=
      (refGraftBuildBucketTreesModel_props localCap bCount bOff bItems
        nextFree0 bRoots0 par0 left0 right0 b).2.2.1
    dsimp only [refGraftBuildBucketTreesModel]
    split_ifs with hcnt
    · dsimp only [refGraftLtBalRes]
      split_ifs with hlt2
      · exact ih u hu d
      · rw [ltBalStep_left_lt_base _ _ _ _ _ _ _ u (Nat.lt_of_lt_of_le hu hnf_ge) d]
        exact ih u hu d
    · exact ih u hu d

lemma refGraftJoinSpineStep_left_lt (bRoots : List ℕ) (spineBase nNE : ℕ)
    (cur0 : ℕ) (par0 left0 right0 : List ℕ) (t : ℕ) :
    ∀ u < spineBase, ∀ d,
      (refGraftJoinSpineStep bRoots spineBase nNE t (cur0, par0, left0, right0)).2.2.1.getD u d =
        left0.getD u d := by
  induction t with
  | zero => intro u _ d; rfl
  | succ t ih =>
    intro u hu d
    dsimp only [refGraftJoinSpineStep]
    wr_set lPrev := (refGraftJoinSpineStep bRoots spineBase nNE t (cur0, par0, left0, right0)).2.2.1
    by_cases hlt : u < lPrev.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlt),
        List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ hlt]
      exact ih u hu d
    · calc (lPrev.set (spineBase + (nNE - 2 - t)) (bRoots.getD (nNE - 2 - t) 0)).getD u d = d :=
            List.getD_eq_default _ _ (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)
        _ = lPrev.getD u d := (List.getD_eq_default lPrev d (Nat.le_of_not_lt hlt)).symm
        _ = left0.getD u d := ih u hu d

lemma refGraftJoinSpineModel_left_lt (nNE spineBase localCap : ℕ)
    (bRoots par0 left0 right0 : List ℕ) :
    ∀ u < spineBase, ∀ d,
      (refGraftJoinSpineModel nNE spineBase localCap bRoots par0 left0 right0).2.2.1.getD u d =
        left0.getD u d := by
  intro u hu d
  unfold refGraftJoinSpineModel
  split_ifs
  · rfl
  · exact refGraftJoinSpineStep_left_lt bRoots spineBase nNE _ par0 left0 right0 (nNE - 1) u hu d

lemma mem_of_mem_set_u {α : Type*} {l : List α} {i : ℕ} {a x : α}
    (hx : x ∈ l.set i a) : x ∈ l ∨ x = a := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [List.length_set] at hj
  rw [List.getElem_set]
  by_cases h : i = j
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp only [h, ↓reduceIte]; exact List.getElem_mem hj)

private lemma list_set_comm_u {α : Type*} (l : List α) {i j : ℕ} (a b : α) (hne : i ≠ j) :
    (l.set i a).set j b = (l.set j b).set i a := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_set]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, hne]
    · simp only [hjk, ↓reduceIte]

/-! ### `refGraftBuildOneLeafTreeU` -/

/-- Builds the unary-wrapped weighted binary tree for one leaf `ell` with `k ≥ 1` units, fills all
`k` fresh internal bags (`nextFree .. nextFree + k - 1`) with `locBag[ell]`, attaches
`ell → uExtra → root`, and returns `nextFree + k` in `O(k * (B + 1) + 1)` time. -/
wram_def refGraftBuildOneLeafTreeU
    (bktLeafP bktTreesP spineP fillBagsP : ℕ)
    (ell, head, k, nextFree, B, localCap, cap,
     pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
     pBCount, pBOff, pBCur, pBItems, pBRoots,
     pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag) {
  Ck := bktLeafP(head, k, cap, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
    pBCount, pBOff, pBCur, pBItems)
  nNE := bktTreesP(Ck + 1, nextFree, localCap, pBCount, pBOff, pBItems, pBRoots,
    pLocPar, pLocLeft, pLocRight)
  spineBase := nextFree + (k - nNE)
  root := spineP(nNE, spineBase, localCap, pBRoots, pLocPar, pLocLeft, pLocRight)
  bl := mem[pLocBL + ell]
  ellOff := ell * B
  nfOff := nextFree * B
  _u := fillBagsP(bl, nextFree, k, B, pLocBag + ellOff, pLocBL, pLocBag + nfOff)
  uExtra := nextFree + (k - 1)
  mem[pLocPar + root] := uExtra
  mem[pLocPar + uExtra] := ell
  mem[pLocLeft + uExtra] := root
  mem[pLocLeft + ell] := uExtra
  return nextFree + k
}

structure RefGraftOneLeafTreeUIn where
  ell : ℕ
  head : ℕ
  k : ℕ
  B : ℕ
  localCap : ℕ
  cap : ℕ
  leafNext : List ℕ
  unitWeight : List ℕ
  unitRoot : List ℕ
  logTbl : List ℕ
  out3 : List ℕ
  st : RefGraftLeafBuildState

irreducible_def RefGraftOneLeafTreeUValid (ws : ℕ) (d : RefGraftOneLeafTreeUIn) : Prop :=
  1 ≤ d.k ∧
  1 ≤ d.cap ∧
  d.leafNext.length = d.unitWeight.length ∧
  d.unitRoot.length = d.leafNext.length ∧
  2 ^ LTree.ceilLog2 d.k ≤ d.logTbl.length ∧
  (∀ q < d.logTbl.length, d.logTbl.getD q 0 = Nat.log 2 q) ∧
  d.out3.length = 3 ∧
  LTree.ceilLog2 d.k + 1 ≤ d.st.bCount.length ∧
  LTree.ceilLog2 d.k + 1 ≤ d.st.bOff.length ∧
  LTree.ceilLog2 d.k + 1 ≤ d.st.bCur.length ∧
  d.k ≤ d.st.bItems.length ∧
  LTree.ceilLog2 d.k + 1 ≤ d.st.bRoots.length ∧
  d.st.locPar.length = d.localCap ∧
  d.st.locLeft.length = d.localCap ∧
  d.st.locRight.length = d.localCap ∧
  d.st.locBL.length = d.localCap ∧
  d.st.locBag.length = d.localCap * d.B ∧
  d.ell < d.st.nextFree ∧
  d.st.locLeft.getD d.ell d.localCap = d.localCap ∧
  d.st.nextFree + d.k ≤ d.localCap ∧
  d.st.locBL.getD d.ell 0 ≤ d.B ∧
  (∀ cid ∈ refGraftWalkLeaf d.leafNext d.head d.k,
    cid < d.leafNext.length ∧ 1 ≤ d.unitWeight.getD cid 0 ∧
    d.unitWeight.getD cid 0 ≤ d.cap ∧ d.unitRoot.getD cid 0 < d.localCap) ∧
  (∀ x ∈ d.st.bItems, x < d.localCap) ∧
  3 * d.cap + 2 ^ LTree.ceilLog2 d.k + 3 * d.localCap + d.localCap * d.B +
    d.st.bItems.length + 2 * d.k + d.B + 96 < 2 ^ ws

def refGraftBuildOneLeafTreeUSpec (ws : ℕ) : Spec RefGraftOneLeafTreeUIn where
  pre := fun d args =>
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ) (pOut3 : ℕ)
      (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ),
      ⌜args = [d.ell, d.head, d.k, d.st.nextFree, d.B, d.localCap, d.cap,
          pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
          pBCount, pBOff, pBCur, pBItems, pBRoots,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag] ∧
        RefGraftOneLeafTreeUValid ws d⌝ *
      RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
        d.leafNext d.unitWeight d.unitRoot d.logTbl *
      Assn.list pOut3 d.out3 *
      RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots
        d.st.bCount d.st.bOff d.st.bCur d.st.bItems d.st.bRoots *
      RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.st.locPar d.st.locLeft d.st.locRight d.st.locBL d.st.locBag
  post := fun d args o =>
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ) (pOut3 : ℕ)
      (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ)
      (out3' : List ℕ),
      let st' := refGraftBuildOneLeafModelU d.ell d.head d.k d.B d.localCap
        d.leafNext d.unitWeight d.unitRoot d.st
      ⌜args = [d.ell, d.head, d.k, d.st.nextFree, d.B, d.localCap, d.cap,
          pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
          pBCount, pBOff, pBCur, pBItems, pBRoots,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag] ∧
        o = st'.nextFree ∧ out3'.length = 3⌝ *
      RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
        d.leafNext d.unitWeight d.unitRoot d.logTbl *
      Assn.list pOut3 out3' *
      RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots
        st'.bCount st'.bOff st'.bCur st'.bItems st'.bRoots *
      RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        st'.locPar st'.locLeft st'.locRight st'.locBL st'.locBag

private lemma refGraftFillBagsModel_append_tail (bl base m B : ℕ)
    (srcRow locBL0 dst1 dst2 : List ℕ)
    (hbl : bl ≤ B) (hsrcL : srcRow.length = B) (hdst1L : dst1.length = m * B) :
    ∀ j ≤ m,
      let r1 := refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)
      let r2 := refGraftFillBagsModel bl base B srcRow j (locBL0, dst1 ++ dst2)
      r2.1 = r1.1 ∧ r2.2 = r1.2 ++ dst2 := by
  intro j hj
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hprev := ih (by wr_omega)
    have hr1L := (refGraftFillBagsModel_lengths bl base m B srcRow locBL0 dst1
      hbl hsrcL hdst1L j (by wr_omega)).2
    have hj1B : (j + 1) * B ≤ m * B := Nat.mul_le_mul_right B hj
    have hjB : j * B ≤ m * B := Nat.mul_le_mul_right B (by wr_omega)
    have hadd : j * B + B = (j + 1) * B := by ring
    dsimp only [refGraftFillBagsModel]
    rw [hprev.1, hprev.2]
    have hfr : flatRow ((refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)).2 ++ dst2) B j =
        flatRow (refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)).2 B j := by
      unfold flatRow
      rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by rw [List.length_drop]; wr_omega)]
    have htk : ((refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)).2 ++ dst2).take (j * B) =
        (refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)).2.take (j * B) :=
      List.take_append_of_le_length (by wr_omega)
    have hdr : ((refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)).2 ++ dst2).drop ((j + 1) * B) =
        (refGraftFillBagsModel bl base B srcRow j (locBL0, dst1)).2.drop ((j + 1) * B) ++ dst2 :=
      List.drop_append_of_le_length (by wr_omega)
    rw [hfr, htk, hdr]
    exact ⟨rfl, by simp [List.append_assoc]⟩

private lemma refGraftFillBagsModel_split_last (bl base k B localCap : ℕ)
    (srcRow locBL0 locBag : List ℕ)
    (hk1 : 1 ≤ k) (hbl : bl ≤ B) (hsrcL : srcRow.length = B)
    (hbagL : locBag.length = localCap * B) (hcap : base + k ≤ localCap) :
    let uExtra := base + (k - 1)
    let bl1 := if 1 < k then (refGraftFillBagsModel bl base B srcRow (k - 1)
      (locBL0, (locBag.drop (base * B)).take ((k - 1) * B))).1 else locBL0
    let bag1 := if 1 < k then refGraftReplaceBagBlock locBag B base (k - 1)
      (refGraftFillBagsModel bl base B srcRow (k - 1)
        (locBL0, (locBag.drop (base * B)).take ((k - 1) * B))).2 else locBag
    let fill1 := refGraftFillBagsModel bl uExtra B srcRow 1
      (bl1, (bag1.drop (uExtra * B)).take B)
    let fillAll := refGraftFillBagsModel bl base B srcRow k
      (locBL0, (locBag.drop (base * B)).take (k * B))
    fill1.1 = fillAll.1 ∧
    refGraftReplaceBagBlock bag1 B uExtra 1 fill1.2 =
      refGraftReplaceBagBlock locBag B base k fillAll.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  by_cases hm0 : m = 0
  · subst hm0
    dsimp only
    simp only [Nat.zero_add, Nat.sub_self, Nat.add_zero, lt_self_iff_false, ↓reduceIte,
      Nat.one_mul, and_self]
  · have h1m : 1 < m + 1 := by wr_omega
    have hsub : m + 1 - 1 = m := by wr_omega
    dsimp only
    simp only [h1m, ↓reduceIte, hsub]
    wr_set dst1 := (locBag.drop (base * B)).take (m * B)
    wr_set dst2 := (locBag.drop ((base + m) * B)).take B
    have hdst1L : dst1.length = m * B := by
      rw [List.length_take, List.length_drop, hbagL]
      have h1 : (base + m) * B ≤ localCap * B := Nat.mul_le_mul_right B (by wr_omega)
      have h2 : (base + m) * B = base * B + m * B := Nat.add_mul ..
      wr_omega
    have hdst2L : dst2.length = B := by
      rw [List.length_take, List.length_drop, hbagL]
      have h1 : (base + m + 1) * B ≤ localCap * B := Nat.mul_le_mul_right B (by wr_omega)
      have h2 : (base + m + 1) * B = (base + m) * B + B := by ring
      wr_omega
    have hdstAll : (locBag.drop (base * B)).take ((m + 1) * B) = dst1 ++ dst2 := by
      have hm1 : (m + 1) * B = m * B + B := by ring
      have hbm : base * B + m * B = (base + m) * B := by ring
      rw [hm1, List.take_add, List.drop_drop, hbm]
    wr_set r1 := refGraftFillBagsModel bl base B srcRow m (locBL0, dst1)
    have hr1L : r1.2.length = m * B :=
      (refGraftFillBagsModel_lengths bl base m B srcRow locBL0 dst1 hbl hsrcL hdst1L m le_rfl).2
    have hprefL : (locBag.take (base * B) ++ r1.2).length = (base + m) * B := by
      rw [List.length_append, List.length_take, hbagL, hr1L]
      have h1 : base * B ≤ localCap * B := Nat.mul_le_mul_right B (by wr_omega)
      have h2 : base * B + m * B = (base + m) * B := by ring
      wr_omega
    have hbag1_drop : (refGraftReplaceBagBlock locBag B base m r1.2).drop ((base + m) * B) =
        locBag.drop ((base + m) * B) := by
      unfold refGraftReplaceBagBlock
      rw [List.drop_append, List.drop_of_length_le (le_of_eq hprefL), hprefL, Nat.sub_self,
        List.drop_zero, List.nil_append]
    have hbag1_take : (refGraftReplaceBagBlock locBag B base m r1.2).take ((base + m) * B) =
        locBag.take (base * B) ++ r1.2 := by
      unfold refGraftReplaceBagBlock
      rw [List.take_append_of_le_length (by wr_omega), ← hprefL, List.take_length]
    have hbag1_drop1 : (refGraftReplaceBagBlock locBag B base m r1.2).drop ((base + m + 1) * B) =
        locBag.drop ((base + (m + 1)) * B) := by
      have h1 : (base + m + 1) * B = (base + m) * B + B := by ring
      have h2 : (base + (m + 1)) * B = (base + m) * B + B := by ring
      rw [h1, h2, ← List.drop_drop, hbag1_drop, List.drop_drop]
    have happ := refGraftFillBagsModel_append_tail bl base m B srcRow locBL0 dst1 dst2 hbl hsrcL hdst1L m le_rfl
    have hfr_m : flatRow (r1.2 ++ dst2) B m = dst2 := by
      unfold flatRow
      rw [List.drop_append, List.drop_of_length_le (le_of_eq hr1L), hr1L, Nat.sub_self,
        List.drop_zero, List.nil_append, List.take_of_length_le (by wr_omega)]
    have hfr_0 : flatRow dst2 B 0 = dst2 := by
      unfold flatRow; simp [List.take_of_length_le (by wr_omega : dst2.length ≤ B)]
    have htk_m : (r1.2 ++ dst2).take (m * B) = r1.2 := by
      rw [List.take_append_of_le_length (by wr_omega), ← hr1L, List.take_length]
    have hdr_m1 : (r1.2 ++ dst2).drop ((m + 1) * B) = [] := by
      have h1 : (r1.2 ++ dst2).length = (m + 1) * B := by
        rw [List.length_append, hr1L, hdst2L]; ring
      rw [List.drop_eq_nil_iff]; wr_omega
    have hfill1_eq : refGraftFillBagsModel bl (base + m) B srcRow 1
        (r1.1, ((refGraftReplaceBagBlock locBag B base m r1.2).drop ((base + m) * B)).take B) =
        (r1.1.set (base + m) bl, srcRow.take bl ++ dst2.drop bl) := by
      rw [hbag1_drop]
      dsimp only [refGraftFillBagsModel]
      rw [Nat.add_zero, Nat.zero_mul, Nat.one_mul, List.take_zero, List.nil_append, hfr_0,
        List.drop_eq_nil_of_le (by wr_omega : dst2.length ≤ B), List.append_nil]
    have hfillAll_eq : refGraftFillBagsModel bl base B srcRow (m + 1)
        (locBL0, (locBag.drop (base * B)).take ((m + 1) * B)) =
        (r1.1.set (base + m) bl, r1.2 ++ (srcRow.take bl ++ dst2.drop bl)) := by
      rw [hdstAll]
      dsimp only [refGraftFillBagsModel]
      rw [happ.1, happ.2, htk_m, hfr_m, hdr_m1, List.append_nil]
    rw [hfill1_eq, hfillAll_eq]
    refine ⟨rfl, ?_⟩
    change (refGraftReplaceBagBlock locBag B base m r1.2).take ((base + m) * B) ++
        (srcRow.take bl ++ dst2.drop bl) ++
        (refGraftReplaceBagBlock locBag B base m r1.2).drop ((base + m + 1) * B) =
      locBag.take (base * B) ++ (r1.2 ++ (srcRow.take bl ++ dst2.drop bl)) ++
        locBag.drop ((base + (m + 1)) * B)
    rw [hbag1_take, hbag1_drop1]
    simp [List.append_assoc]

private lemma refGraftLeafBuildState_eq {a b : RefGraftLeafBuildState}
    (h1 : a.nextFree = b.nextFree) (h2 : a.bCount = b.bCount) (h3 : a.bOff = b.bOff)
    (h4 : a.bCur = b.bCur) (h5 : a.bItems = b.bItems) (h6 : a.bRoots = b.bRoots)
    (h7 : a.locPar = b.locPar) (h8 : a.locLeft = b.locLeft) (h9 : a.locRight = b.locRight)
    (h10 : a.locBL = b.locBL) (h11 : a.locBag = b.locBag) : a = b := by
  cases a; cases b; simp only at *; subst_vars; rfl

private lemma refGraftBuildOneLeafModelU_eq_parts
    (ell head k B localCap : ℕ) (leafNext unitWeight unitRoot : List ℕ)
    (st : RefGraftLeafBuildState)
    (hk1 : 1 ≤ k) (hlL : st.locLeft.length = localCap) (hbagL : st.locBag.length = localCap * B)
    (hell_lt : ell < st.nextFree) (hcap : st.nextFree + k ≤ localCap)
    (hell_leaf : st.locLeft.getD ell localCap = localCap)
    (hbl_ell : st.locBL.getD ell 0 ≤ B)
    (bktRes : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
    (hbkt : bktRes = refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
      st.bCount st.bOff st.bCur st.bItems)
    (Ck : ℕ) (hCk : bktRes.1 = Ck)
    (btRes : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
    (hbt : btRes = refGraftBuildBucketTreesModel localCap bktRes.2.2.1 bktRes.2.2.2.1
      bktRes.2.2.2.2.2 (Ck + 1) (0, st.nextFree, st.bRoots, st.locPar, st.locLeft, st.locRight))
    (spRes : ℕ × List ℕ × List ℕ × List ℕ)
    (hsp : spRes = refGraftJoinSpineModel btRes.1 (st.nextFree + (k - btRes.1)) localCap
      btRes.2.2.1 btRes.2.2.2.1 btRes.2.2.2.2.1 btRes.2.2.2.2.2)
    (fillRes : List ℕ × List ℕ)
    (hfill : fillRes = refGraftFillBagsModel (st.locBL.getD ell 0) st.nextFree B
      (flatRow st.locBag B ell) k (st.locBL, (st.locBag.drop (st.nextFree * B)).take (k * B))) :
    let uExtra := st.nextFree + (k - 1)
    refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot st =
      ⟨st.nextFree + k, bktRes.2.2.1, bktRes.2.2.2.1, bktRes.2.2.2.2.1, bktRes.2.2.2.2.2,
        btRes.2.2.1, (spRes.2.1.set spRes.1 uExtra).set uExtra ell,
        (spRes.2.2.1.set uExtra spRes.1).set ell uExtra, spRes.2.2.2,
        fillRes.1, refGraftReplaceBagBlock st.locBag B st.nextFree k fillRes.2⟩ := by
  have hbtP := refGraftBuildBucketTreesModel_props localCap bktRes.2.2.1 bktRes.2.2.2.1
    bktRes.2.2.2.2.2 st.nextFree st.bRoots st.locPar st.locLeft st.locRight (Ck + 1)
  dsimp only at hbtP; rw [← hbt] at hbtP
  have hspL := refGraftJoinSpineModel_lengths btRes.1 (st.nextFree + (k - btRes.1)) localCap
    btRes.2.2.1 btRes.2.2.2.1 btRes.2.2.2.2.1 btRes.2.2.2.2.2
  dsimp only at hspL; rw [← hsp] at hspL
  have hleft2_ell : spRes.2.2.1.getD ell localCap = localCap := by
    rw [hsp, refGraftJoinSpineModel_left_lt _ _ _ _ _ _ _ ell (by wr_omega) localCap,
      hbt, refGraftBuildBucketTreesModel_left_lt _ _ _ _ _ _ _ _ _ _ ell hell_lt localCap,
      hell_leaf]
  have hleft2_len : spRes.2.2.1.length = localCap := by
    rw [hspL.2.1, hbtP.2.2.2.2.2.1, hlL]
  have hsrcL : (flatRow st.locBag B ell).length = B := flatRow_length hbagL (by wr_omega)
  have hsplit := refGraftFillBagsModel_split_last (st.locBL.getD ell 0) st.nextFree k B localCap
    (flatRow st.locBag B ell) st.locBL st.locBag hk1 hbl_ell hsrcL hbagL hcap
  dsimp only at hsplit
  rw [← hfill] at hsplit
  dsimp only [refGraftBuildOneLeafModelU, refGraftBuildOneLeafModel]
  rw [← hbkt, hCk, ← hbt, ← hsp]
  have hroot_get : (if spRes.2.2.1.getD ell localCap = localCap
      then spRes.2.2.1.set ell spRes.1
      else spRes.2.2.1).getD ell localCap = spRes.1 := by
    simp only [hleft2_ell, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hleft2_len]; wr_omega), List.getElem_set_self]
  apply refGraftLeafBuildState_eq
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp only; rw [hroot_get, List.set_set]
  · dsimp only; rw [hroot_get]; simp only [hleft2_ell, ↓reduceIte]
    rw [list_set_comm_u _ _ _ (by wr_omega : ell ≠ st.nextFree + (k - 1)), List.set_set]
  · dsimp only; simp only [hleft2_ell, ↓reduceIte]
  · dsimp only; convert hsplit.1 using 2; split_ifs <;> rfl
  · dsimp only; convert hsplit.2 using 2 <;> (split_ifs <;> rfl)

private irreducible_def RefGraftLocTree3Assn (pPar pLeft pRight : ℕ)
    (par left right : List ℕ) : Assn :=
  Assn.list pPar par * Assn.list pLeft left * Assn.list pRight right

private irreducible_def RefGraftLocBag2Assn (pBL pBag : ℕ) (bl bag : List ℕ) : Assn :=
  Assn.list pBL bl * Assn.list pBag bag

set_option maxHeartbeats 1200000 in
theorem refGraftBuildOneLeafTreeU_meets {ws : ℕ} {prog : Program}
    {f bktLeafP bktTreesP spineP fillBagsP : ℕ}
    (hp : prog.procs[f]? = some
      (refGraftBuildOneLeafTreeU bktLeafP bktTreesP spineP fillBagsP))
    (hbktL : Meets ws prog bktLeafP
      ((refGraftBucketOneLeafScaledSpec ws).withCost fun d _ => 530 * d.k + 350))
    (hbktT : Meets ws prog bktTreesP
      ((refGraftBuildBucketTreesSpec ws).withCost fun d _ =>
        110 * ((List.range d.nB).map fun j => d.bCount.getD j 0).sum + 130 * d.nB + 35))
    (hsp : Meets ws prog spineP
      ((refGraftJoinSpineWramSpec ws).withCost fun d _ => 80 * d.nNE + 45))
    (hfill : Meets ws prog fillBagsP
      ((refGraftFillBagsSpec ws).withCost fun d _ => d.nInt * (35 * d.bl + 65) + 30)) :
    Meets ws prog f ((refGraftBuildOneLeafTreeUSpec ws).withCost fun d _ =>
      d.k * (35 * d.B + 950) + 800) := by
  sep_enter d with hvalid
  rw [RefGraftOneLeafTreeUValid_def] at hvalid
  rcases hvalid with ⟨hk1, hcap1, hlen1, hlen2, hlogL, hlogSpec, houtL,
    hbcL, hboL, hbuL, hbiL, hbrL, hparL, hleftL, hrightL, hblL, hbagL,
    hell_lt, hell_leaf, hcap, hbl_ell, hdom, hitems0Lt, hws⟩
  sep_words
  wr_set Ck := LTree.ceilLog2 d.k
  have hpow_pos : 0 < 2 ^ Ck := Nat.two_pow_pos Ck
  have hCk_le_k : Ck ≤ d.k := by
    have h1 := LTree.ceilLog2_le_log_add_one d.k
    have h2 : Nat.log 2 d.k < d.k := Nat.log_lt_self 2 (by wr_omega)
    wr_omega
  have hBktP := refGraftBucketOneLeafModel_props (head := d.head) (k := d.k) (localCap := d.localCap)
    (leafNext := d.leafNext) (unitWeight := d.unitWeight) (unitRoot := d.unitRoot)
    (bCount0 := d.st.bCount) (bOff0 := d.st.bOff) (bCur0 := d.st.bCur) (bItems0 := d.st.bItems)
    hk1 hbcL hboL hbuL hbiL (fun cid hcid => (hdom cid hcid).2.2.2)
  obtain ⟨bktRes, hbkt_def⟩ : ∃ v, v = refGraftBucketOneLeafModel d.head d.k d.leafNext
      d.unitWeight d.unitRoot d.st.bCount d.st.bOff d.st.bCur d.st.bItems := ⟨_, rfl⟩
  rw [← hbkt_def] at hBktP
  wr_set bc := bktRes.2.2.1
  wr_set bo := bktRes.2.2.2.1
  wr_set bcur := bktRes.2.2.2.2.1
  wr_set bItems := bktRes.2.2.2.2.2
  have hCk_res : bktRes.1 = Ck := hBktP.1
  have hbc_len : bc.length = d.st.bCount.length := hBktP.2.1
  have hbo_len : bo.length = d.st.bOff.length := hBktP.2.2.1
  have hbu_len : bcur.length = d.st.bCur.length := hBktP.2.2.2.1
  have hbi_len : bItems.length = d.st.bItems.length := hBktP.2.2.2.2.1
  have hbc_sum : ((List.range (Ck + 1)).map fun j => bc.getD j 0).sum = d.k := by
    rw [← hCk_res]; exact hBktP.2.2.2.2.2.1
  have hslice_ok : ∀ b < Ck + 1, bo.getD b 0 + bc.getD b 0 ≤ bItems.length := fun b hb => by
    have h1 := (hBktP.2.2.2.2.2.2.1 b (by rw [hCk_res]; wr_omega)).2.1
    dsimp only [bo, bc]; wr_omega
  have hbItems_all_lt : ∀ x ∈ bItems, x < d.localCap := by
    intro x hx
    have hx' : x ∈ (refGraftBucketOneLeafModel d.head d.k d.leafNext d.unitWeight d.unitRoot
        d.st.bCount d.st.bOff d.st.bCur d.st.bItems).2.2.2.2.2 := by
      dsimp only [bItems] at hx; rw [hbkt_def] at hx; exact hx
    dsimp only [refGraftBucketOneLeafModel] at hx'
    have hmem_sc : ∀ i ≤ d.k, ∀ y ∈ (refGraftBucketScatterModel d.k
        ((refGraftWalkLeaf d.leafNext d.head d.k).map fun cid => d.unitWeight.getD cid 0).sum
        d.leafNext d.unitWeight d.unitRoot d.head
        (refGraftBucketPrefixModel
          (refGraftBucketCountModel d.k
            ((refGraftWalkLeaf d.leafNext d.head d.k).map fun cid => d.unitWeight.getD cid 0).sum
            d.leafNext d.unitWeight d.head
            (List.replicate (LTree.ceilLog2 d.k + 1) 0 ++ d.st.bCount.drop (LTree.ceilLog2 d.k + 1)) d.k).2
          (LTree.ceilLog2 d.k + 1) (0, d.st.bOff, d.st.bCur)).2.2 d.st.bItems i).2.2,
        y < d.localCap := by
      intro i hi
      induction i with
      | zero => exact hitems0Lt
      | succ i ih =>
        intro y hy
        dsimp only [refGraftBucketScatterModel] at hy
        rcases mem_of_mem_set_u hy with hpre | rfl
        · exact ih (by wr_omega) y hpre
        · rw [refGraftBucketScatterModel_cur]
          have hcur_eq := refGraftSumWalkModel_cur_eq d.leafNext d.unitWeight d.head d.k i hi
          have hcur_mem : (refGraftSumWalkModel d.leafNext d.unitWeight d.head i).2 ∈
              refGraftWalkLeaf d.leafNext d.head d.k := by
            rw [hcur_eq, List.getD_eq_getElem (refGraftWalkLeaf d.leafNext d.head d.k) 0
              (by rw [refGraftWalkLeaf_length]; exact hi)]
            exact List.getElem_mem _
          exact (hdom _ hcur_mem).2.2.2
    exact hmem_sc d.k le_rfl x hx'
  have hBT_valid : RefGraftBuildBucketsValid ws
      ⟨Ck + 1, d.st.nextFree, d.localCap, bc, bo, bItems, d.st.bRoots,
        d.st.locPar, d.st.locLeft, d.st.locRight⟩ := by
    rw [RefGraftBuildBucketsValid_def]; dsimp only
    have hws' : 3 * d.localCap + bItems.length + (Ck + 1) + 64 < 2 ^ ws := by
      rw [hbi_len]; dsimp only [Ck] at hCk_le_k ⊢; wr_omega
    refine ⟨by wr_omega, by wr_omega, hbrL, hparL, hleftL, hrightL, hslice_ok, hbItems_all_lt,
      by rw [hbc_sum]; wr_omega, hws'⟩
  obtain ⟨btRes, hbt_def⟩ : ∃ v, v = refGraftBuildBucketTreesModel d.localCap bc bo bItems (Ck + 1)
      (0, d.st.nextFree, d.st.bRoots, d.st.locPar, d.st.locLeft, d.st.locRight) := ⟨_, rfl⟩
  have hbtP := refGraftBuildBucketTreesModel_props d.localCap bc bo bItems
    d.st.nextFree d.st.bRoots d.st.locPar d.st.locLeft d.st.locRight (Ck + 1)
  dsimp only at hbtP; rw [← hbt_def] at hbtP
  have hnNE_pos : 0 < btRes.1 := by
    rw [hbt_def]; exact refGraftBuildBucketTreesModel_nNE_pos (by rw [hbc_sum]; wr_omega)
  have hnNE_le_k : btRes.1 ≤ d.k := by
    have h1 := hbtP.2.1; rw [hbc_sum] at h1; wr_omega
  have hroots_lt : ∀ j < btRes.1, btRes.2.2.1.getD j 0 < d.localCap := by
    rw [hbt_def]
    exact refGraftBuildBucketTreesModel_roots_lt hbrL (by rw [hbc_sum]; wr_omega) hbItems_all_lt
      hslice_ok (Ck + 1) le_rfl
  wr_set spineBase := d.st.nextFree + (d.k - btRes.1)
  have hsp_cap : spineBase + (btRes.1 - 1) ≤ d.localCap := by
    dsimp only [spineBase]; wr_omega
  obtain ⟨spRes, hsp_def⟩ : ∃ v, v = refGraftJoinSpineModel btRes.1 spineBase d.localCap
      btRes.2.2.1 btRes.2.2.2.1 btRes.2.2.2.2.1 btRes.2.2.2.2.2 := ⟨_, rfl⟩
  have hspL := refGraftJoinSpineModel_lengths btRes.1 spineBase d.localCap
    btRes.2.2.1 btRes.2.2.2.1 btRes.2.2.2.2.1 btRes.2.2.2.2.2
  dsimp only at hspL; rw [← hsp_def] at hspL
  have hroot_lt : spRes.1 < d.localCap := by
    rw [hsp_def]; dsimp only [refGraftJoinSpineModel]
    split_ifs
    · exact hroots_lt 0 hnNE_pos
    · wr_omega
  sep_apply (show RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
      d.leafNext d.unitWeight d.unitRoot d.logTbl =
      Assn.list pLeafNext d.leafNext * Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl d.logTbl from by
    rw [RefGraftLeafROAssn_def])
  sep_apply (show RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots
      d.st.bCount d.st.bOff d.st.bCur d.st.bItems d.st.bRoots =
      Assn.list pBCount d.st.bCount * Assn.list pBOff d.st.bOff * Assn.list pBCur d.st.bCur *
      Assn.list pBItems d.st.bItems * Assn.list pBRoots d.st.bRoots from by
    rw [RefGraftBucketScrAssn_def])
  have hBktL_valid : RefGraftBucketLeafScaledValid ws
      ⟨d.head, d.k, d.cap, d.leafNext, d.unitWeight, d.unitRoot, d.logTbl, d.out3,
        d.st.bCount, d.st.bOff, d.st.bCur, d.st.bItems⟩ := by
    rw [RefGraftBucketLeafScaledValid_def]; dsimp only
    have hws' : 3 * d.cap + 2 ^ LTree.ceilLog2 d.k + 2 * d.k + 64 < 2 ^ ws := by
      dsimp only [Ck] at hws; wr_omega
    refine ⟨hk1, hcap1, hlen1, hlen2, hlogL, hlogSpec, houtL, hbcL, hboL, hbuL, hbiL,
      fun cid hcid => ⟨(hdom cid hcid).1, (hdom cid hcid).2.1, (hdom cid hcid).2.2.1⟩, hws'⟩
  sep_step from ((⟨d.head, d.k, d.cap, d.leafNext, d.unitWeight, d.unitRoot, d.logTbl, d.out3,
    d.st.bCount, d.st.bOff, d.st.bCur, d.st.bItems⟩ : RefGraftBucketLeafScaledIn))
  rw [← hbkt_def] at hCk_1 ⊢
  have hCk_eq_ret : Ck_1 = Ck := by rw [hCk_1, hCk_res]
  subst hCk_eq_ret
  sep_apply (show Assn.list pLeafNext d.leafNext * Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl d.logTbl =
      RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl
        d.leafNext d.unitWeight d.unitRoot d.logTbl from by
    rw [RefGraftLeafROAssn_def])
  sep_apply (show RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
      d.st.locPar d.st.locLeft d.st.locRight d.st.locBL d.st.locBag =
      Assn.list pLocPar d.st.locPar * Assn.list pLocLeft d.st.locLeft *
      Assn.list pLocRight d.st.locRight *
      RefGraftLocBag2Assn pLocBL pLocBag d.st.locBL d.st.locBag from by
    rw [RefGraftLocTreeBagAssn_def, RefGraftLocBag2Assn_def]; ac_rfl)
  sep_words
  sep_step from ((⟨Ck + 1, d.st.nextFree, d.localCap, bc, bo, bItems, d.st.bRoots,
    d.st.locPar, d.st.locLeft, d.st.locRight⟩ : RefGraftBuildBucketsIn))
  rw [← hbt_def] at hnNE ⊢
  have hnNE1 : nNE = btRes.1 := hnNE; subst hnNE1
  sep_step -- spineBase := nextFree + (k - nNE)
  have hsb1 : spineBase_1 = spineBase := hspineBase_1; subst hsb1
  sep_step from ((⟨btRes.1, spineBase, d.localCap, btRes.2.2.1,
    btRes.2.2.2.1, btRes.2.2.2.2.1, btRes.2.2.2.2.2⟩ : RefGraftJoinSpineIn))
  rw [← hsp_def] at hroot ⊢
  have hroot1 : root = spRes.1 := hroot; subst hroot1
  sep_apply (show Assn.list pBCount bc * Assn.list pBOff bo * Assn.list pBCur bcur *
      Assn.list pBItems bItems * Assn.list pBRoots btRes.2.2.1 =
      RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots bc bo bcur bItems btRes.2.2.1 from by
    rw [RefGraftBucketScrAssn_def])
  sep_apply (show Assn.list pLocPar spRes.2.1 * Assn.list pLocLeft spRes.2.2.1 *
      Assn.list pLocRight spRes.2.2.2 =
      RefGraftLocTree3Assn pLocPar pLocLeft pLocRight spRes.2.1 spRes.2.2.1 spRes.2.2.2 from by
    rw [RefGraftLocTree3Assn_def])
  sep_apply (show RefGraftLocBag2Assn pLocBL pLocBag d.st.locBL d.st.locBag =
      Assn.list pLocBL d.st.locBL * Assn.list pLocBag d.st.locBag from by
    rw [RefGraftLocBag2Assn_def])
  sep_words
  have hpar2L : spRes.2.1.length = d.localCap := by rw [hspL.1, hbtP.2.2.2.2.1, hparL]
  have hleft2L : spRes.2.2.1.length = d.localCap := by rw [hspL.2.1, hbtP.2.2.2.2.2.1, hleftL]
  have hpBL_end : pLocBL + d.localCap ≤ 2 ^ ws := by
    have := ‹d.st.locBL ≠ [] → pLocBL + d.st.locBL.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega : 0 < d.st.locBL.length))
    wr_omega
  have hpPar_end : pLocPar + d.localCap ≤ 2 ^ ws := by
    have := ‹d.st.locPar ≠ [] → pLocPar + d.st.locPar.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega : 0 < d.st.locPar.length))
    wr_omega
  have hpLeft_end : pLocLeft + d.localCap ≤ 2 ^ ws := by
    have := ‹d.st.locLeft ≠ [] → pLocLeft + d.st.locLeft.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega : 0 < d.st.locLeft.length))
    wr_omega
  have hpBag_end : 0 < d.localCap * d.B → pLocBag + d.localCap * d.B ≤ 2 ^ ws := fun h => by
    have := ‹d.st.locBag ≠ [] → pLocBag + d.st.locBag.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega : 0 < d.st.locBag.length))
    wr_omega
  have hpBL_ell : pLocBL + d.ell < 2 ^ ws := by wr_omega
  wr_set blVal := d.st.locBL[d.ell]'(by wr_omega)
  have hbl_get : d.st.locBL.getD d.ell 0 = blVal := List.getD_eq_getElem _ _ (by wr_omega)
  have hbl_le_B : blVal ≤ d.B := by rw [← hbl_get]; exact hbl_ell
  have hellB_le : d.ell * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
  have hnfB_le : d.st.nextFree * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
  wr_set uExtra := d.st.nextFree + (d.k - 1)
  have huExtra_lt : uExtra < d.localCap := by wr_omega
  have huB_le : uExtra * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
  have hB_le_locB : d.B ≤ d.localCap * d.B := Nat.le_mul_of_pos_left d.B (by wr_omega)
  have hpBag_ell : pLocBag + d.ell * d.B < 2 ^ ws := by
    by_cases hB0 : d.B = 0
    · rw [hB0]; simp; assumption
    · have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega))
      have h1 : (d.ell + 1) * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have h2 : d.ell * d.B + d.B = (d.ell + 1) * d.B := by ring
      wr_omega
  have hpBag_nf : pLocBag + d.st.nextFree * d.B < 2 ^ ws := by
    by_cases hB0 : d.B = 0
    · rw [hB0]; simp; assumption
    · have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega))
      have h1 : (d.st.nextFree + 1) * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have h2 : d.st.nextFree * d.B + d.B = (d.st.nextFree + 1) * d.B := by ring
      wr_omega
  have hsrcL : (flatRow d.st.locBag d.B d.ell).length = d.B := flatRow_length hbagL (by wr_omega)
  have hdstL : ((d.st.locBag.drop (d.st.nextFree * d.B)).take (d.k * d.B)).length = d.k * d.B := by
    rw [List.length_take, List.length_drop, hbagL]
    have h1 : (d.st.nextFree + d.k) * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B hcap
    have h2 : (d.st.nextFree + d.k) * d.B = d.st.nextFree * d.B + d.k * d.B := Nat.add_mul ..
    wr_omega
  obtain ⟨fillRes, hfillRes⟩ : ∃ v, v = refGraftFillBagsModel blVal d.st.nextFree d.B
      (flatRow d.st.locBag d.B d.ell) d.k
      (d.st.locBL, (d.st.locBag.drop (d.st.nextFree * d.B)).take (d.k * d.B)) := ⟨_, rfl⟩
  have hfillL : fillRes.1.length = d.st.locBL.length ∧ fillRes.2.length = d.k * d.B := by
    rw [hfillRes]
    exact refGraftFillBagsModel_lengths blVal d.st.nextFree d.k d.B
      (flatRow d.st.locBag d.B d.ell) d.st.locBL
      ((d.st.locBag.drop (d.st.nextFree * d.B)).take (d.k * d.B))
      hbl_le_B hsrcL hdstL d.k le_rfl
  have hpPar_r : pLocPar + spRes.1 < 2 ^ ws := by wr_omega
  have hpPar_u : pLocPar + uExtra < 2 ^ ws := by wr_omega
  have hpLeft_u : pLocLeft + uExtra < 2 ^ ws := by wr_omega
  have hpLeft_ell : pLocLeft + d.ell < 2 ^ ws := by wr_omega
  have hroot_parL : spRes.1 < spRes.2.1.length := hpar2L.symm ▸ hroot_lt
  have hu_parL : uExtra < (spRes.2.1.set spRes.1 uExtra).length := by rw [List.length_set, hpar2L]; exact huExtra_lt
  have hu_leftL : uExtra < spRes.2.2.1.length := hleft2L.symm ▸ huExtra_lt
  have hell_leftL : d.ell < (spRes.2.2.1.set uExtra spRes.1).length := by rw [List.length_set, hleft2L]; wr_omega
  sep_step -- bl := mem[pLocBL + ell]
  have hbl1 : bl = blVal := hbl; subst hbl1
  sep_step -- ellOff := ell * B
  have heo1 : ellOff = d.ell * d.B := hellOff; subst heo1
  sep_step -- nfOff := nextFree * B
  have hnfo1 : nfOff = d.st.nextFree * d.B := hnfOff; subst hnfo1
  sep_apply (refGraft_locBag_split_leaf_and_block pLocBag hbagL hell_lt hcap)
  have hnf_bl : d.st.nextFree + d.k ≤ d.st.locBL.length := by wr_omega
  have hws_f : d.k * d.B + d.st.locBL.length + d.B + 32 < 2 ^ ws := by
    have : d.k * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
    wr_omega
  sep_step from ((⟨blVal, d.st.nextFree, d.k, d.B, flatRow d.st.locBag d.B d.ell,
    d.st.locBL, (d.st.locBag.drop (d.st.nextFree * d.B)).take (d.k * d.B)⟩ :
    RefGraftFillBagsIn))
  rw [← hfillRes]
  sep_apply (refGraft_locBag_join_leaf_and_block pLocBag hbagL hell_lt hcap hfillL.2)
  sep_apply (show Assn.list pLocBL fillRes.1 *
      Assn.list pLocBag (refGraftReplaceBagBlock d.st.locBag d.B d.st.nextFree d.k fillRes.2) =
      RefGraftLocBag2Assn pLocBL pLocBag fillRes.1
        (refGraftReplaceBagBlock d.st.locBag d.B d.st.nextFree d.k fillRes.2) from by
    rw [RefGraftLocBag2Assn_def])
  sep_apply (show RefGraftLocTree3Assn pLocPar pLocLeft pLocRight spRes.2.1 spRes.2.2.1 spRes.2.2.2 =
      Assn.list pLocPar spRes.2.1 * Assn.list pLocLeft spRes.2.2.1 *
      Assn.list pLocRight spRes.2.2.2 from by
    rw [RefGraftLocTree3Assn_def])
  sep_step -- uExtra := nextFree + (k - 1)
  have hu1 : uExtra_1 = uExtra := huExtra_1; subst hu1
  sep_step -- mem[pLocPar + root] := uExtra
  sep_step -- mem[pLocPar + uExtra] := ell
  sep_step -- mem[pLocLeft + uExtra] := root
  sep_step -- mem[pLocLeft + ell] := uExtra
  sep_apply (show Assn.list pLocPar ((spRes.2.1.set spRes.1 uExtra).set uExtra d.ell) *
      Assn.list pLocLeft ((spRes.2.2.1.set uExtra spRes.1).set d.ell uExtra) *
      Assn.list pLocRight spRes.2.2.2 *
      RefGraftLocBag2Assn pLocBL pLocBag fillRes.1
        (refGraftReplaceBagBlock d.st.locBag d.B d.st.nextFree d.k fillRes.2) =
      RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        ((spRes.2.1.set spRes.1 uExtra).set uExtra d.ell)
        ((spRes.2.2.1.set uExtra spRes.1).set d.ell uExtra) spRes.2.2.2
        fillRes.1 (refGraftReplaceBagBlock d.st.locBag d.B d.st.nextFree d.k fillRes.2) from by
    rw [RefGraftLocTreeBagAssn_def, RefGraftLocBag2Assn_def]; ac_rfl)
  have hst'_eq : refGraftBuildOneLeafModelU d.ell d.head d.k d.B d.localCap
      d.leafNext d.unitWeight d.unitRoot d.st =
      ⟨d.st.nextFree + d.k, bc, bo, bcur, bItems, btRes.2.2.1,
        (spRes.2.1.set spRes.1 uExtra).set uExtra d.ell,
        (spRes.2.2.1.set uExtra spRes.1).set d.ell uExtra, spRes.2.2.2,
        fillRes.1, refGraftReplaceBagBlock d.st.locBag d.B d.st.nextFree d.k fillRes.2⟩ :=
    refGraftBuildOneLeafModelU_eq_parts d.ell d.head d.k d.B d.localCap
      d.leafNext d.unitWeight d.unitRoot d.st hk1 hleftL hbagL hell_lt hcap hell_leaf hbl_ell
      bktRes hbkt_def Ck hCk_res btRes hbt_def spRes hsp_def fillRes
      (by rw [hbl_get]; exact hfillRes)
  rw [hst'_eq]
  clear hst'_eq hfillRes hBktP hbkt_def hbt_def hsp_def hBT_valid hBktL_valid
  sep_step -- return nextFree + k
  · have hbl_mul : ((d.k * (35 * blVal + 65) : ℕ) : ℤ) ≤ ((d.k * (35 * d.B + 65) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_left d.k (by wr_omega))
    have hsplit_k : d.k * (35 * d.B + 950) = d.k * (35 * d.B + 65) + 885 * d.k := by ring
    rw [hbc_sum, hsplit_k]
    push_cast at hbl_mul ⊢
    wr_omega

end

end MinorDecomp.Dyn
