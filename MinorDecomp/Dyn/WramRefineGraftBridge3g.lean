module

public import MinorDecomp.Dyn.WramRefineGraftBridge3f
public import MinorDecomp.Dyn.WramRefineGraftBridge3c
public import MinorDecomp.Dyn.WramRefineGraftBridge2c
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3b-4 Pure Semantic Bridge: Multi-Leaf Weighted Tree Loop

Defines the unary-wrapped single-leaf and multi-leaf models `refGraftBuildOneLeafModelU` and
`refGraftBuildWeightedTreesModelU` (allocating `k` fresh nodes per non-empty leaf `ell < mX`:
the `k - 1` internal nodes of `refGraftWeightedLTree` plus the unary wrapper node
`uExtra = nextFree + (k - 1)` matching `treeOf B = BTree.unary B (attachDirect ...)` in
`refGraftFinal`). Proves:

* `refGraftBuildOneLeafModelU_realizes`: single-leaf realization as a direct corollary of
  `refGraftBuildOneLeafModel_realizes` (`WramRefineGraftBridge3f`).
* `refGraftBuildWeightedTreesModelU_realizes`: multi-leaf induction over `ell ≤ mX`, establishing
  `kNew = mX + cn.nCN + p1.numComps ≤ S_base` and packaging the final local arrays into
  `RefGraftPhase3bOut`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open scoped Classical

/-! ## Section 1: Unary-Wrapped Single-Leaf and Multi-Leaf Models -/

section RefGraftWeightedUModels

/-- Every leaf of `refGraftWeightedLTree w xs hne` belongs to `xs` (unconditionally, without
requiring positive weights). -/
lemma refGraftWeightedLTree_leaves_sub {α : Type*} (w : α → ℕ) (xs : List α) (hne : xs ≠ []) :
    ∀ x ∈ (refGraftWeightedLTree w xs hne).leaves, x ∈ xs := by
  intro x hx
  unfold refGraftWeightedLTree at hx
  dsimp only [] at hx
  wr_set nonEmptyTrees := (List.range (LTree.ceilLog2 xs.length + 1)).filterMap fun i =>
    let Gi := xs.filter fun a => decide (refGraftCappedBucket xs.length (xs.map w).sum (w a) = i)
    if h : Gi = [] then none else some (refGraftHeapLTree Gi h)
  by_cases hneT : nonEmptyTrees = []
  · rw [dite_eq_left hneT] at hx
    simp only [LTree.leaves, List.mem_singleton] at hx
    rw [hx]; exact List.head_mem hne
  · rw [dite_eq_right hneT] at hx
    have hsp_l : ∀ (l : List (LTree α)) (h : l ≠ []), x ∈ (refGraftJoinSpine l h).leaves →
        ∃ t ∈ l, x ∈ t.leaves := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons t rest ih =>
        intro h hx'
        cases rest with
        | nil => exact ⟨t, List.mem_cons_self .., hx'⟩
        | cons t2 r2 =>
          simp only [refGraftJoinSpine, LTree.leaves, List.mem_append] at hx'
          rcases hx' with h1 | h2
          · exact ⟨t, List.mem_cons_self .., h1⟩
          · obtain ⟨t', ht', hx''⟩ := ih (List.cons_ne_nil t2 r2) h2
            exact ⟨t', List.mem_cons_of_mem _ ht', hx''⟩
    obtain ⟨t, ht, hxt⟩ := hsp_l _ hneT hx
    rw [List.mem_filterMap] at ht
    obtain ⟨b, _, hb_eq⟩ := ht
    dsimp only at hb_eq
    split_ifs at hb_eq with hnil
    injection hb_eq with ht_eq
    rw [← ht_eq] at hxt
    exact (List.mem_filter.mp ((refGraftHeapLTree_leaves_perm _ hnil).mem_iff.mp hxt)).1

/-- Single-leaf weighted-tree builder with the unary wrapper node `uExtra = st.nextFree + (k - 1)`
between leaf `ell` and the root of `refGraftWeightedLTree`, matching `treeOf B = BTree.unary B ...`
in `refGraftFinal`. Consumes `k` fresh slots `Finset.Ico st.nextFree (st.nextFree + k)`. -/
def refGraftBuildOneLeafModelU (ell head k B localCap : ℕ)
    (leafNext unitWeight unitRoot : List ℕ) (st : RefGraftLeafBuildState) :
    RefGraftLeafBuildState :=
  let st1 := refGraftBuildOneLeafModel ell head k B localCap leafNext unitWeight unitRoot st
  let uExtra := st.nextFree + (k - 1)
  let root := st1.locLeft.getD ell localCap
  let par' := (st1.locPar.set root uExtra).set uExtra ell
  let left' := (st1.locLeft.set uExtra root).set ell uExtra
  let right' := st1.locRight
  let blEll := st.locBL.getD ell 0
  let srcRow := flatRow st.locBag B ell
  let dstSlice := (st1.locBag.drop (uExtra * B)).take B
  let fill1 := refGraftFillBagsModel blEll uExtra B srcRow 1 (st1.locBL, dstSlice)
  let bag' := refGraftReplaceBagBlock st1.locBag B uExtra 1 fill1.2
  { nextFree := st.nextFree + k
    bCount := st1.bCount
    bOff := st1.bOff
    bCur := st1.bCur
    bItems := st1.bItems
    bRoots := st1.bRoots
    locPar := par'
    locLeft := left'
    locRight := right'
    locBL := fill1.1
    locBag := bag' }

/-- Multi-leaf loop over `ell = 0 .. mX - 1` calling `refGraftBuildOneLeafModelU` for every leaf
with `0 < leafCount[ell]`. -/
def refGraftBuildWeightedTreesModelU (B localCap : ℕ)
    (leafHead leafCount leafNext unitWeight unitRoot : List ℕ) :
    ℕ → RefGraftLeafBuildState → RefGraftLeafBuildState
  | 0, st => st
  | ell + 1, st =>
    let st' := refGraftBuildWeightedTreesModelU B localCap
      leafHead leafCount leafNext unitWeight unitRoot ell st
    let k := leafCount.getD ell 0
    if 0 < k then
      refGraftBuildOneLeafModelU ell (leafHead.getD ell 0) k B localCap
        leafNext unitWeight unitRoot st'
    else st'

private lemma refGraftFillBagsModel_one_replace {uExtra B localCap bl : ℕ}
    {srcRow locBL locBag : List ℕ}
    (hblL : locBL.length = localCap) (hbfL : locBag.length = localCap * B)
    (hu_lt : uExtra < localCap)
    (hsrcL : srcRow.length = B)
    (hsrc_pad : srcRow.drop bl = List.replicate (B - bl) 0)
    (hzero : flatRow locBag B uExtra = List.replicate B 0) :
    let dstSlice := (locBag.drop (uExtra * B)).take B
    let fill1 := refGraftFillBagsModel bl uExtra B srcRow 1 (locBL, dstSlice)
    let bag' := refGraftReplaceBagBlock locBag B uExtra 1 fill1.2
    fill1.1.length = localCap ∧ bag'.length = localCap * B ∧
    fill1.1.getD uExtra 0 = bl ∧ flatRow bag' B uExtra = srcRow ∧
    (∀ u < localCap, u ≠ uExtra →
      fill1.1.getD u 0 = locBL.getD u 0 ∧ flatRow bag' B u = flatRow locBag B u) := by
  have hdst_eq : (locBag.drop (uExtra * B)).take B = flatRow locBag B uExtra := rfl
  have hdstL : ((locBag.drop (uExtra * B)).take B).length = B := flatRow_length hbfL hu_lt
  have hfill1_eq : refGraftFillBagsModel bl uExtra B srcRow 1 (locBL, (locBag.drop (uExtra * B)).take B) =
      (locBL.set uExtra bl, srcRow.take bl ++ ((locBag.drop (uExtra * B)).take B).drop bl) := by
    change (let st := refGraftFillBagsModel bl uExtra B srcRow 0 (locBL, (locBag.drop (uExtra * B)).take B)
      let rowNew := srcRow.take bl ++ (flatRow st.2 B 0).drop bl
      (st.1.set (uExtra + 0) bl, st.2.take (0 * B) ++ rowNew ++ st.2.drop ((0 + 1) * B))) = _
    dsimp only [refGraftFillBagsModel, flatRow]
    simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.take_zero, List.drop_zero,
      List.nil_append, List.take_of_length_le (le_of_eq hdstL),
      List.drop_of_length_le (le_of_eq hdstL), List.append_nil]
  have hrow_eq : srcRow.take bl ++ ((locBag.drop (uExtra * B)).take B).drop bl = srcRow := by
    rw [hdst_eq, hzero, List.drop_replicate, ← hsrc_pad, List.take_append_drop]
  dsimp only
  rw [hfill1_eq, hrow_eq]
  have htkL : (locBag.take (uExtra * B)).length = uExtra * B := by
    rw [List.length_take, hbfL]; exact Nat.min_eq_left (Nat.mul_le_mul_right B (le_of_lt hu_lt))
  have hbagL : (refGraftReplaceBagBlock locBag B uExtra 1 srcRow).length = localCap * B :=
    refGraftReplaceBagBlock_length hbfL (by wr_omega) (by simpa using hsrcL)
  refine ⟨by rw [List.length_set, hblL], hbagL, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hblL]; exact hu_lt), List.getElem_set_self]
  · unfold refGraftReplaceBagBlock flatRow
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (le_of_eq htkL), htkL,
      List.nil_append, Nat.sub_self, List.drop_zero, List.take_append_of_le_length (le_of_eq hsrcL.symm),
      List.take_of_length_le (le_of_eq hsrcL)]
  · intro u hu hne
    constructor
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hblL]; exact hu),
        List.getElem_set_ne hne.symm, ← List.getD_eq_getElem _ _ (by rw [hblL]; exact hu)]
    · unfold refGraftReplaceBagBlock flatRow
      by_cases hlt : u < uExtra
      · have huB : (u + 1) * B ≤ uExtra * B := Nat.mul_le_mul_right B hlt
        have hadd : (u + 1) * B = u * B + B := by ring
        rw [List.append_assoc, List.drop_append_of_le_length (by rw [htkL]; wr_omega),
          List.take_append_of_le_length (by rw [List.length_drop, htkL]; wr_omega),
          List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
      · have hge : uExtra + 1 ≤ u := by wr_omega
        have h2 : (locBag.take (uExtra * B) ++ srcRow).length = (uExtra + 1) * B := by
          rw [List.length_append, htkL, hsrcL]; ring
        have h3 : (uExtra + 1) * B ≤ u * B := Nat.mul_le_mul_right B hge
        rw [List.drop_append, List.drop_of_length_le (by rw [h2]; exact h3), List.nil_append, h2,
          List.drop_drop, Nat.add_sub_of_le h3]

/-- Exact realization of `refGraftBuildOneLeafModelU`: builds `refGraftWeightedLTree` over the `k ≥ 1`
units of leaf `ell` using `Finset.Ico st.nextFree (st.nextFree + (k - 1))`, inserts the unary
wrapper node `uExtra = st.nextFree + (k - 1)` between `ell` and `root`, fills all `k` fresh bags
with `flatRow st.locBag B ell`, and leaves all other nodes untouched. -/
lemma refGraftBuildOneLeafModelU_realizes {ell head k B localCap : ℕ}
    {leafNext unitWeight unitRoot : List ℕ} {st : RefGraftLeafBuildState}
    (hk1 : 1 ≤ k)
    (hbcL : LTree.ceilLog2 k + 1 ≤ st.bCount.length)
    (hboL : LTree.ceilLog2 k + 1 ≤ st.bOff.length)
    (hbuL : LTree.ceilLog2 k + 1 ≤ st.bCur.length)
    (hbiL : k ≤ st.bItems.length)
    (hbrL : LTree.ceilLog2 k + 1 ≤ st.bRoots.length)
    (hpL : st.locPar.length = localCap) (hlL : st.locLeft.length = localCap)
    (hrL : st.locRight.length = localCap) (hblL : st.locBL.length = localCap)
    (hbfL : st.locBag.length = localCap * B)
    (hell_lt : ell < st.nextFree)
    (hell_leaf : st.locLeft.getD ell localCap = localCap ∧ st.locRight.getD ell localCap = localCap)
    (hbl_ell : st.locBL.getD ell 0 ≤ B)
    (hbag_ell_pad : (flatRow st.locBag B ell).drop (st.locBL.getD ell 0) = List.replicate (B - st.locBL.getD ell 0) 0)
    (hfresh_empty : ∀ u, st.nextFree ≤ u ∧ u < st.nextFree + k →
      st.locPar.getD u localCap = localCap ∧ st.locLeft.getD u localCap = localCap ∧
      st.locRight.getD u localCap = localCap ∧ st.locBL.getD u 0 = 0 ∧
      flatRow st.locBag B u = List.replicate B 0)
    (hcap : st.nextFree + k ≤ localCap)
    (hwalk_roots_lt : ∀ cid ∈ refGraftWalkLeaf leafNext head k, unitRoot.getD cid 0 < localCap)
    (hwalk_roots_nd : ((refGraftWalkLeaf leafNext head k).map fun cid => unitRoot.getD cid 0).Nodup)
    (hwalk_roots_disj_int : ∀ cid ∈ refGraftWalkLeaf leafNext head k,
      ¬ (st.nextFree ≤ unitRoot.getD cid 0 ∧ unitRoot.getD cid 0 < st.nextFree + k)) :
    let st' := refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot st
    let walk := refGraftWalkLeaf leafNext head k
    let hne : walk ≠ [] := List.ne_nil_of_length_pos (by rw [refGraftWalkLeaf_length]; wr_omega)
    let lt := (refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map
      (fun cid => unitRoot.getD cid 0)
    let uExtra := st.nextFree + (k - 1)
    ∃ root < localCap,
      st'.nextFree = st.nextFree + k ∧
      st'.bCount.length = st.bCount.length ∧ st'.bOff.length = st.bOff.length ∧
      st'.bCur.length = st.bCur.length ∧ st'.bItems.length = st.bItems.length ∧
      st'.bRoots.length = st.bRoots.length ∧
      st'.locPar.length = localCap ∧ st'.locLeft.length = localCap ∧
      st'.locRight.length = localCap ∧ st'.locBL.length = localCap ∧
      st'.locBag.length = localCap * B ∧
      RefGraftLTreeFlat localCap st'.locPar st'.locLeft st'.locRight lt root uExtra
        (Finset.Ico st.nextFree uExtra) ∧
      st'.locPar.getD uExtra localCap = ell ∧
      st'.locLeft.getD uExtra localCap = root ∧
      st'.locRight.getD uExtra localCap = localCap ∧
      st'.locLeft.getD ell localCap = uExtra ∧
      st'.locRight.getD ell localCap = localCap ∧
      (∀ u, st.nextFree ≤ u ∧ u < st.nextFree + k →
        st'.locBL.getD u 0 = st.locBL.getD ell 0 ∧
        flatRow st'.locBag B u = flatRow st.locBag B ell) ∧
      (∀ u < localCap, u ∉ walk.map (fun cid => unitRoot.getD cid 0) →
        ¬ (st.nextFree ≤ u ∧ u < st.nextFree + k) →
        st'.locPar.getD u localCap = st.locPar.getD u localCap) ∧
      (∀ u < localCap, u ≠ ell → ¬ (st.nextFree ≤ u ∧ u < st.nextFree + k) →
        st'.locLeft.getD u localCap = st.locLeft.getD u localCap ∧
        st'.locRight.getD u localCap = st.locRight.getD u localCap) ∧
      (∀ u < localCap, ¬ (st.nextFree ≤ u ∧ u < st.nextFree + k) →
        st'.locBL.getD u 0 = st.locBL.getD u 0 ∧
        flatRow st'.locBag B u = flatRow st.locBag B u) := by
  have h1_lens := refGraftBuildOneLeafModel_lengths (head := head) (leafNext := leafNext)
    (unitWeight := unitWeight) (unitRoot := unitRoot) hk1 hbcL hboL hbuL hbiL hbl_ell hbfL
    (lt_of_lt_of_le hell_lt (by wr_omega)) (by wr_omega)
  have h1_real := refGraftBuildOneLeafModel_realizes (unitWeight := unitWeight) hk1 hbcL hboL hbuL hbiL hbrL
    hpL hlL hrL hblL hbfL hell_lt hell_leaf hbl_ell hbag_ell_pad
    (fun u hu => (hfresh_empty u ⟨hu.1, by wr_omega⟩).2.2.2.2)
    (by wr_omega) hwalk_roots_lt hwalk_roots_nd
    (fun cid hcid h => hwalk_roots_disj_int cid hcid ⟨h.1, by wr_omega⟩)
  obtain ⟨root, hroot_lt, hnf1, hflat1, hl_ell1, hr_ell1, hbag1_in, hpar1_out, hlr1_out, hbag1_out⟩ := h1_real
  wr_set st1 := refGraftBuildOneLeafModel ell head k B localCap leafNext unitWeight unitRoot st
  wr_set uExtra := st.nextFree + (k - 1)
  have huE_lt : uExtra < localCap := by dsimp only [uExtra]; wr_omega
  have hell_lt_cap : ell < localCap := lt_of_lt_of_le hell_lt (by wr_omega)
  have huE_ne_ell : uExtra ≠ ell := by dsimp only [uExtra]; wr_omega
  have huE_not_int1 : ¬ (st.nextFree ≤ uExtra ∧ uExtra < st.nextFree + (k - 1)) := by
    dsimp only [uExtra]; wr_omega
  have huE_not_walk : uExtra ∉ (refGraftWalkLeaf leafNext head k).map (fun cid => unitRoot.getD cid 0) := by
    intro hm; rw [List.mem_map] at hm
    obtain ⟨cid, hcid, hEq⟩ := hm
    exact hwalk_roots_disj_int cid hcid (by rw [hEq]; dsimp only [uExtra]; wr_omega)
  have hroot_ne_uE : root ≠ uExtra := by
    intro he; subst he
    rcases hflat1.root_mem_or_leaf with hm | hl
    · exact huE_not_int1 (Finset.mem_Ico.mp hm)
    · have hroot_par1 := hflat1.root_par
      have huE_par1 : st1.locPar.getD uExtra localCap = localCap := by
        rw [hpar1_out uExtra huE_lt huE_not_walk huE_not_int1]
        exact (hfresh_empty uExtra ⟨by dsimp only [uExtra]; wr_omega, by dsimp only [uExtra]; wr_omega⟩).1
      rw [huE_par1] at hroot_par1; wr_omega
  have hp1L : st1.locPar.length = localCap := h1_lens.2.2.2.2.2.2.1.trans hpL
  have hl1L : st1.locLeft.length = localCap := h1_lens.2.2.2.2.2.2.2.1.trans hlL
  have hr1L : st1.locRight.length = localCap := h1_lens.2.2.2.2.2.2.2.2.1.trans hrL
  have hbl1L : st1.locBL.length = localCap := h1_lens.2.2.2.2.2.2.2.2.2.1.trans hblL
  have hbf1L : st1.locBag.length = localCap * B := h1_lens.2.2.2.2.2.2.2.2.2.2
  have huE_bag1 : flatRow st1.locBag B uExtra = List.replicate B 0 :=
    (hbag1_out uExtra huE_lt huE_not_int1).2.trans
      (hfresh_empty uExtra ⟨by dsimp only [uExtra]; wr_omega, by dsimp only [uExtra]; wr_omega⟩).2.2.2.2
  have huE_lr1 : st1.locLeft.getD uExtra localCap = localCap ∧ st1.locRight.getD uExtra localCap = localCap := by
    have h := hlr1_out uExtra huE_lt huE_ne_ell huE_not_int1
    have h0 := hfresh_empty uExtra ⟨by dsimp only [uExtra]; wr_omega, by dsimp only [uExtra]; wr_omega⟩
    exact ⟨h.1.trans h0.2.1, h.2.trans h0.2.2.1⟩
  have hfill1 := refGraftFillBagsModel_one_replace hbl1L hbf1L huE_lt
    (flatRow_length hbfL hell_lt_cap) hbag_ell_pad huE_bag1
  -- Reparent lt from ell to uExtra, and frame the extra writes
  have hdisj_il1 : ∀ u ∈ Finset.Ico st.nextFree uExtra,
      u ∉ ((refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) (refGraftWalkLeaf leafNext head k)
        (List.ne_nil_of_length_pos (by rw [refGraftWalkLeaf_length]; wr_omega))).map
        fun cid => unitRoot.getD cid 0).leaves := by
    intro u hu hm
    rw [LTree.leaves_map, List.mem_map] at hm
    obtain ⟨cid, hcid, hEq⟩ := hm
    have hcw := refGraftWeightedLTree_leaves_sub _ _ _ cid hcid
    have := Finset.mem_Ico.mp hu
    exact hwalk_roots_disj_int cid hcw ⟨by wr_omega, by wr_omega⟩
  have hrep := hflat1.reparent hp1L hdisj_il1 (newPar := uExtra)
  have hflat_final : RefGraftLTreeFlat localCap
      ((st1.locPar.set root uExtra).set uExtra ell)
      ((st1.locLeft.set uExtra root).set ell uExtra)
      st1.locRight
      ((refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) (refGraftWalkLeaf leafNext head k)
        (List.ne_nil_of_length_pos (by rw [refGraftWalkLeaf_length]; wr_omega))).map
        fun cid => unitRoot.getD cid 0)
      root uExtra (Finset.Ico st.nextFree uExtra) := by
    refine hrep.frame (fun u hu => ?_) (fun u hu => ?_) (fun _ _ => rfl)
    · have hu_lt : u < localCap := hu.elim (hflat1.ints_lt u) (hflat1.leaves_lt u)
      have hu_ne_uE : u ≠ uExtra := by
        rcases hu with huI | huL
        · have := Finset.mem_Ico.mp huI; wr_omega
        · intro he; subst he
          rw [LTree.leaves_map, List.mem_map] at huL
          obtain ⟨cid, hcid, hEq⟩ := huL
          exact huE_not_walk (List.mem_map.mpr ⟨cid, refGraftWeightedLTree_leaves_sub _ _ _ cid hcid, hEq⟩)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hp1L]; exact hu_lt),
        List.getElem_set_ne hu_ne_uE.symm,
        ← List.getD_eq_getElem _ _ (by rw [List.length_set, hp1L]; exact hu_lt)]
    · have hu_rng := Finset.mem_Ico.mp hu
      have hu_lt : u < localCap := by wr_omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hl1L]; exact hu_lt),
        List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
        ← List.getD_eq_getElem _ _ (by rw [hl1L]; exact hu_lt)]
  have hst'_eq : refGraftBuildOneLeafModelU ell head k B localCap leafNext unitWeight unitRoot st =
      { nextFree := st.nextFree + k
        bCount := st1.bCount, bOff := st1.bOff, bCur := st1.bCur, bItems := st1.bItems,
        bRoots := st1.bRoots,
        locPar := (st1.locPar.set root uExtra).set uExtra ell,
        locLeft := (st1.locLeft.set uExtra root).set ell uExtra,
        locRight := st1.locRight,
        locBL := (refGraftFillBagsModel (st.locBL.getD ell 0) uExtra B (flatRow st.locBag B ell) 1
          (st1.locBL, (st1.locBag.drop (uExtra * B)).take B)).1,
        locBag := refGraftReplaceBagBlock st1.locBag B uExtra 1
          (refGraftFillBagsModel (st.locBL.getD ell 0) uExtra B (flatRow st.locBag B ell) 1
            (st1.locBL, (st1.locBag.drop (uExtra * B)).take B)).2 } := by
    unfold refGraftBuildOneLeafModelU
    dsimp only
    rw [hl_ell1]
  dsimp only
  rw [hst'_eq]
  dsimp only
  refine ⟨root, hroot_lt, rfl, h1_lens.2.1, h1_lens.2.2.1, h1_lens.2.2.2.1,
    h1_lens.2.2.2.2.1, h1_lens.2.2.2.2.2.1,
    by rw [List.length_set, List.length_set, hp1L],
    by rw [List.length_set, List.length_set, hl1L], hr1L, hfill1.1, hfill1.2.1,
    hflat_final, ?_, ?_, huE_lr1.2, ?_, hr_ell1, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hp1L]; exact huE_lt),
      List.getElem_set_self]
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hl1L]; exact huE_lt),
      List.getElem_set_ne huE_ne_ell.symm, List.getElem_set_self]
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hl1L]; exact hell_lt_cap),
      List.getElem_set_self]
  · intro u hu
    by_cases hue : u = uExtra
    · subst hue; exact ⟨hfill1.2.2.1, hfill1.2.2.2.1⟩
    · have h1 := hbag1_in u ⟨hu.1, by dsimp only [uExtra] at hue; wr_omega⟩
      have h2 := hfill1.2.2.2.2 u (lt_of_lt_of_le hu.2 hcap) hue
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · intro u hu huW huInt
    have hu_ne_uE : u ≠ uExtra := fun he => huInt ⟨by dsimp only [uExtra] at he; wr_omega, by dsimp only [uExtra] at he; wr_omega⟩
    have hu_ne_root : u ≠ root := by
      intro he; subst he
      rcases hflat1.root_mem_or_leaf with hm | hl
      · have := Finset.mem_Ico.mp hm; exact huInt ⟨this.1, by wr_omega⟩
      · rw [LTree.leaves_map, List.mem_map] at hl
        obtain ⟨cid, hcid, hEq⟩ := hl
        exact huW (List.mem_map.mpr ⟨cid, refGraftWeightedLTree_leaves_sub _ _ _ cid hcid, hEq⟩)
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hp1L]; exact hu),
      List.getElem_set_ne hu_ne_uE.symm, List.getElem_set_ne hu_ne_root.symm,
      ← List.getD_eq_getElem _ _ (by rw [hp1L]; exact hu)]
    exact hpar1_out u hu huW (fun h => huInt ⟨h.1, by wr_omega⟩)
  · intro u hu huEll huInt
    have hu_ne_uE : u ≠ uExtra := fun he => huInt ⟨by dsimp only [uExtra] at he; wr_omega, by dsimp only [uExtra] at he; wr_omega⟩
    have h1 := hlr1_out u hu huEll (fun h => huInt ⟨h.1, by wr_omega⟩)
    refine ⟨?_, h1.2⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, List.length_set, hl1L]; exact hu),
      List.getElem_set_ne huEll.symm, List.getElem_set_ne hu_ne_uE.symm,
      ← List.getD_eq_getElem _ _ (by rw [hl1L]; exact hu)]
    exact h1.1
  · intro u hu huInt
    have hu_ne_uE : u ≠ uExtra := fun he => huInt ⟨by dsimp only [uExtra] at he; wr_omega, by dsimp only [uExtra] at he; wr_omega⟩
    have h1 := hbag1_out u hu (fun h => huInt ⟨h.1, by wr_omega⟩)
    have h2 := hfill1.2.2.2.2 u hu hu_ne_uE
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end RefGraftWeightedUModels

/-! ## Section 2: Multi-Leaf Loop Realization & `RefGraftPhase3bOut` -/

section RefGraftMultiLeafBridge

/-- Sum of `leafCount[0..mX)` equals `numComps` when every `cid < numComps` maps to a leaf `< mX`. -/
lemma refGraftLeafCountSum_eq_numComps {targetLeaf leafCount : List ℕ} {mX numComps : ℕ}
    (htgt_lt : ∀ cid < numComps, targetLeaf.getD cid 0 < mX)
    (hcnt : ∀ ell < mX, leafCount.getD ell 0 = (refGraftLeafComps targetLeaf numComps ell).length) :
    refGraftLeafCountSum leafCount mX = numComps := by
  have h1 : ∀ a ≤ numComps,
      ((List.range mX).map fun ell => (refGraftLeafComps targetLeaf a ell).length).sum = a := by
    intro a; induction a with
    | zero =>
      intro _
      have hnil : ∀ ell, refGraftLeafComps targetLeaf 0 ell = [] := fun ell =>
        List.eq_nil_iff_forall_not_mem.mpr fun cid hc => by have := refGraftLeafComps_lt hc; wr_omega
      simp [hnil]
    | succ a ih =>
      intro ha
      have hprev := ih (by wr_omega)
      have ha_lt : targetLeaf.getD a 0 < mX := htgt_lt a (by wr_omega)
      have hstep : ∀ ell < mX,
          (refGraftLeafComps targetLeaf (a + 1) ell).length =
            (refGraftLeafComps targetLeaf a ell).length + if targetLeaf.getD a 0 = ell then 1 else 0 := by
        intro ell _
        rw [refGraftLeafComps_succ]
        split_ifs <;> simp
      have hmap : (List.range mX).map (fun ell => (refGraftLeafComps targetLeaf (a + 1) ell).length) =
          (List.range mX).map (fun ell =>
            (refGraftLeafComps targetLeaf a ell).length + if targetLeaf.getD a 0 = ell then 1 else 0) :=
        List.map_congr_left fun ell hell => hstep ell (List.mem_range.mp hell)
      rw [hmap]
      have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons x rest ihr => simp [ihr]; wr_omega
      rw [hsum_add, hprev]
      have hsum_one : ∀ (n k : ℕ), k < n →
          ((List.range n).map fun ell => if k = ell then 1 else 0).sum = 1 := by
        intro n; induction n with
        | zero => intro k hk; wr_omega
        | succ n ihn =>
          intro k hk
          rw [List.range_succ, List.map_append, List.sum_append]
          by_cases hkn : k = n
          · subst hkn
            have hz : ((List.range k).map fun ell => if k = ell then 1 else 0).sum = 0 := by
              rw [List.sum_eq_zero_iff]; intro x hx; rw [List.mem_map] at hx
              obtain ⟨ell, hell, rfl⟩ := hx
              have := List.mem_range.mp hell; simp [show k ≠ ell by wr_omega]
            simp [hz]
          · simp [ihn k (by wr_omega), hkn]
      rw [hsum_one mX (targetLeaf.getD a 0) ha_lt]
  unfold refGraftLeafCountSum
  have hcongr : (List.range mX).map (fun ell => leafCount.getD ell 0) =
      (List.range mX).map (fun ell => (refGraftLeafComps targetLeaf numComps ell).length) :=
    List.map_congr_left fun ell hell => hcnt ell (List.mem_range.mp hell)
  rw [hcongr]
  exact h1 numComps le_rfl

/-- Multi-leaf semantic induction for `refGraftBuildWeightedTreesModelU`. -/
lemma refGraftBuildWeightedTreesModelU_realizes
    {B mX numComps localCap : ℕ}
    {targetLeaf leafHead leafCount leafNext unitWeight unitRoot : List ℕ}
    {st0 : RefGraftLeafBuildState}
    (hmX_le_nf0 : mX ≤ st0.nextFree)
    (hbcL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bCount.length)
    (hboL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bOff.length)
    (hbuL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bCur.length)
    (hbiL : ∀ ell < mX, 0 < leafCount.getD ell 0 → leafCount.getD ell 0 ≤ st0.bItems.length)
    (hbrL : ∀ ell < mX, 0 < leafCount.getD ell 0 → LTree.ceilLog2 (leafCount.getD ell 0) + 1 ≤ st0.bRoots.length)
    (hpL : st0.locPar.length = localCap) (hlL : st0.locLeft.length = localCap)
    (hrL : st0.locRight.length = localCap) (hblL : st0.locBL.length = localCap)
    (hbfL : st0.locBag.length = localCap * B)
    (htgt_lt : ∀ cid < numComps, targetLeaf.getD cid 0 < mX)
    (hcnt_eq : ∀ ell < mX, leafCount.getD ell 0 = (refGraftLeafComps targetLeaf numComps ell).length)
    (hwalk_eq : ∀ ell < mX,
      refGraftWalkLeaf leafNext (leafHead.getD ell 0) (leafCount.getD ell 0) =
        refGraftLeafComps targetLeaf numComps ell)
    (hleaf_empty : ∀ ell < mX, 0 < leafCount.getD ell 0 →
      st0.locLeft.getD ell localCap = localCap ∧ st0.locRight.getD ell localCap = localCap)
    (hbl_ell : ∀ ell < mX, st0.locBL.getD ell 0 ≤ B)
    (hbag_ell_pad : ∀ ell < mX,
      (flatRow st0.locBag B ell).drop (st0.locBL.getD ell 0) = List.replicate (B - st0.locBL.getD ell 0) 0)
    (hfresh_empty : ∀ u, st0.nextFree ≤ u ∧ u < st0.nextFree + numComps →
      st0.locPar.getD u localCap = localCap ∧ st0.locLeft.getD u localCap = localCap ∧
      st0.locRight.getD u localCap = localCap ∧ st0.locBL.getD u 0 = 0 ∧
      flatRow st0.locBag B u = List.replicate B 0)
    (hcap : st0.nextFree + numComps ≤ localCap)
    (hroots_lt : ∀ cid < numComps, unitRoot.getD cid 0 < localCap)
    (hroots_inj : ∀ c1 < numComps, ∀ c2 < numComps, unitRoot.getD c1 0 = unitRoot.getD c2 0 → c1 = c2)
    (hroots_disj_int : ∀ cid < numComps,
      ¬ (st0.nextFree ≤ unitRoot.getD cid 0 ∧ unitRoot.getD cid 0 < st0.nextFree + numComps)) :
    ∀ ell (hell_le : ell ≤ mX),
      let st := refGraftBuildWeightedTreesModelU B localCap
        leafHead leafCount leafNext unitWeight unitRoot ell st0
      let used := refGraftLeafCountSum leafCount ell
      st.nextFree = st0.nextFree + used ∧
      st.bCount.length = st0.bCount.length ∧ st.bOff.length = st0.bOff.length ∧
      st.bCur.length = st0.bCur.length ∧ st.bItems.length = st0.bItems.length ∧
      st.bRoots.length = st0.bRoots.length ∧
      st.locPar.length = localCap ∧ st.locLeft.length = localCap ∧
      st.locRight.length = localCap ∧ st.locBL.length = localCap ∧
      st.locBag.length = localCap * B ∧
      (∀ j (hj_lt : j < ell), ∀ hj : 0 < leafCount.getD j 0,
        let baseJ := st0.nextFree + refGraftLeafCountSum leafCount j
        let kJ := leafCount.getD j 0
        let uExtraJ := baseJ + (kJ - 1)
        let walkJ := refGraftLeafComps targetLeaf numComps j
        let hneJ : walkJ ≠ [] := List.ne_nil_of_length_pos (by rw [← hcnt_eq j (lt_of_lt_of_le hj_lt hell_le)]; exact hj)
        let ltJ := (refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walkJ hneJ).map
          (fun cid => unitRoot.getD cid 0)
        ∃ rootJ < localCap,
          RefGraftLTreeFlat localCap st.locPar st.locLeft st.locRight ltJ rootJ uExtraJ
            (Finset.Ico baseJ uExtraJ) ∧
          st.locPar.getD uExtraJ localCap = j ∧
          st.locLeft.getD uExtraJ localCap = rootJ ∧
          st.locRight.getD uExtraJ localCap = localCap ∧
          st.locLeft.getD j localCap = uExtraJ ∧
          st.locRight.getD j localCap = localCap ∧
          (∀ u, baseJ ≤ u ∧ u < baseJ + kJ →
            st.locBL.getD u 0 = st0.locBL.getD j 0 ∧
            flatRow st.locBag B u = flatRow st0.locBag B j)) ∧
      (∀ u < localCap,
        (∀ cid < numComps, targetLeaf.getD cid 0 < ell → u ≠ unitRoot.getD cid 0) →
        ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + used) →
        st.locPar.getD u localCap = st0.locPar.getD u localCap) ∧
      (∀ u < localCap,
        (∀ j < ell, 0 < leafCount.getD j 0 → u ≠ j) →
        ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + used) →
        st.locLeft.getD u localCap = st0.locLeft.getD u localCap ∧
        st.locRight.getD u localCap = st0.locRight.getD u localCap) ∧
      (∀ u < localCap, ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + used) →
        st.locBL.getD u 0 = st0.locBL.getD u 0 ∧
        flatRow st.locBag B u = flatRow st0.locBag B u) := by
  have hsum_mono : ∀ {a b : ℕ}, a ≤ b →
      refGraftLeafCountSum leafCount a ≤ refGraftLeafCountSum leafCount b := by
    intro a b hab; induction b with
    | zero =>
      have ha0 : a = 0 := by wr_omega
      subst ha0; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · unfold refGraftLeafCountSum
        rw [List.range_succ, List.map_append, List.sum_append]
        have := ih (by wr_omega); unfold refGraftLeafCountSum at this; wr_omega
  have hsum_total : refGraftLeafCountSum leafCount mX = numComps :=
    refGraftLeafCountSum_eq_numComps htgt_lt hcnt_eq
  intro ell; induction ell with
  | zero =>
    intro _
    dsimp only [refGraftBuildWeightedTreesModelU, refGraftLeafCountSum]
    rw [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hpL, hlL, hrL, hblL, hbfL,
      fun _ h => by wr_omega, fun _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ ell ih =>
    intro hell
    have hell_lt : ell < mX := by wr_omega
    have hprev := ih (by wr_omega)
    wr_set used := refGraftLeafCountSum leafCount ell
    wr_set k := leafCount.getD ell 0
    have hsum_step : refGraftLeafCountSum leafCount (ell + 1) = used + k := by
      unfold refGraftLeafCountSum
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rfl
    have hsum_le : used + k ≤ numComps := by
      rw [← hsum_step, ← hsum_total]; exact hsum_mono hell
    by_cases hk : 0 < k
    · have hstep_eq : refGraftBuildWeightedTreesModelU B localCap
          leafHead leafCount leafNext unitWeight unitRoot (ell + 1) st0 =
          refGraftBuildOneLeafModelU ell (leafHead.getD ell 0) k B localCap
            leafNext unitWeight unitRoot
            (refGraftBuildWeightedTreesModelU B localCap
              leafHead leafCount leafNext unitWeight unitRoot ell st0) := by
        show (if 0 < k then _ else _) = _
        rw [ite_eq_left_iff.mpr fun h => absurd hk h]
      dsimp only
      rw [hstep_eq]
      clear ih hstep_eq
      revert hprev
      generalize refGraftBuildWeightedTreesModelU B localCap
        leafHead leafCount leafNext unitWeight unitRoot ell st0 = stG
      rintro ⟨hnf, hbc, hbo, hbu, hbi, hbr, hp, hl, hr, hbl, hbf, hdone, hpar_u, hlr_u, hbag_u⟩
      have hwalk_ell := hwalk_eq ell hell_lt
      have hwalk_roots_lt : ∀ cid ∈ refGraftWalkLeaf leafNext (leafHead.getD ell 0) k,
          unitRoot.getD cid 0 < localCap := fun cid hcid => by
        rw [hwalk_ell, refGraftLeafComps_mem_iff] at hcid
        exact hroots_lt cid hcid.1
      have hwalk_roots_nd : ((refGraftWalkLeaf leafNext (leafHead.getD ell 0) k).map
          fun cid => unitRoot.getD cid 0).Nodup := by
        rw [hwalk_ell]
        refine List.Nodup.map_on ?_ (refGraftLeafComps_nodup targetLeaf numComps ell)
        intro c1 hc1 c2 hc2 heq
        rw [refGraftLeafComps_mem_iff] at hc1 hc2
        exact hroots_inj c1 hc1.1 c2 hc2.1 heq
      have hwalk_roots_disj : ∀ cid ∈ refGraftWalkLeaf leafNext (leafHead.getD ell 0) k,
          ¬ (stG.nextFree ≤ unitRoot.getD cid 0 ∧ unitRoot.getD cid 0 < stG.nextFree + k) := fun cid hcid h => by
        rw [hwalk_ell, refGraftLeafComps_mem_iff] at hcid
        exact hroots_disj_int cid hcid.1 ⟨by wr_omega, by wr_omega⟩
      have hell_lr : stG.locLeft.getD ell localCap = localCap ∧ stG.locRight.getD ell localCap = localCap := by
        have h1 := hlr_u ell (by wr_omega) (fun j hj _ => by wr_omega) (by wr_omega)
        have h2 := hleaf_empty ell hell_lt hk
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      have hell_bag : stG.locBL.getD ell 0 = st0.locBL.getD ell 0 ∧
          flatRow stG.locBag B ell = flatRow st0.locBag B ell :=
        hbag_u ell (by wr_omega) (by wr_omega)
      have hfresh_ell : ∀ u, stG.nextFree ≤ u ∧ u < stG.nextFree + k →
          stG.locPar.getD u localCap = localCap ∧ stG.locLeft.getD u localCap = localCap ∧
          stG.locRight.getD u localCap = localCap ∧ stG.locBL.getD u 0 = 0 ∧
          flatRow stG.locBag B u = List.replicate B 0 := fun u hu => by
        have hu_lt : u < localCap := by wr_omega
        have h0 := hfresh_empty u ⟨by wr_omega, by wr_omega⟩
        have hpu := hpar_u u hu_lt (fun cid hcid _ he => hroots_disj_int cid hcid ⟨by wr_omega, by wr_omega⟩) (by wr_omega)
        have hlru := hlr_u u hu_lt (fun j hj _ => by wr_omega) (by wr_omega)
        have hbu := hbag_u u hu_lt (by wr_omega)
        exact ⟨hpu.trans h0.1, hlru.1.trans h0.2.1, hlru.2.trans h0.2.2.1, hbu.1.trans h0.2.2.2.1,
          hbu.2.trans h0.2.2.2.2⟩
      have hone := refGraftBuildOneLeafModelU_realizes (unitWeight := unitWeight) hk
        (by rw [hbc]; exact hbcL ell hell_lt hk) (by rw [hbo]; exact hboL ell hell_lt hk)
        (by rw [hbu]; exact hbuL ell hell_lt hk) (by rw [hbi]; exact hbiL ell hell_lt hk)
        (by rw [hbr]; exact hbrL ell hell_lt hk)
        hp hl hr hbl hbf (by wr_omega) hell_lr (by rw [hell_bag.1]; exact hbl_ell ell hell_lt)
        (by rw [hell_bag.1, hell_bag.2]; exact hbag_ell_pad ell hell_lt)
        hfresh_ell (by wr_omega) hwalk_roots_lt hwalk_roots_nd hwalk_roots_disj
      revert hone
      generalize refGraftBuildOneLeafModelU ell (leafHead.getD ell 0) k B localCap
        leafNext unitWeight unitRoot stG = st'
      rintro ⟨rootE, hrootE_lt, hnf', hbc', hbo', hbu', hbi', hbr', hp', hl', hr', hbl', hbf',
        hflatE, hp_uE, hl_uE, hr_uE, hl_ell', hr_ell', hbagE, hpar_u', hlr_u', hbag_u'⟩
      have hnot_walk_other : ∀ cid < numComps, targetLeaf.getD cid 0 < ell →
          unitRoot.getD cid 0 ∉ (refGraftWalkLeaf leafNext (leafHead.getD ell 0) k).map
            (fun cid => unitRoot.getD cid 0) := by
        intro cid hcid htl hm
        rw [hwalk_ell, List.mem_map] at hm
        obtain ⟨c2, hc2, heq⟩ := hm
        rw [refGraftLeafComps_mem_iff] at hc2
        have := hroots_inj c2 hc2.1 cid hcid heq
        subst this; wr_omega
      refine ⟨by rw [hnf', hnf, hsum_step]; wr_omega, hbc'.trans hbc, hbo'.trans hbo, hbu'.trans hbu,
        hbi'.trans hbi, hbr'.trans hbr, hp', hl', hr', hbl', hbf', ?_, ?_, ?_, ?_⟩
      · intro j hj hjk
        by_cases hje : j = ell
        · subst hje
          have hwalk_congr : ∀ (l1 l2 : List ℕ) (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 →
              refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) l1 h1 =
                refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) l2 h2 := by
            intro l1 l2 h1 h2 heq; subst heq; rfl
          refine ⟨rootE, hrootE_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hnf]
            convert hflatE using 2
            exact hwalk_congr _ _ _ _ hwalk_ell.symm
          · rw [← hnf]; exact hp_uE
          · rw [← hnf]; exact hl_uE
          · rw [← hnf]; exact hr_uE
          · rw [← hnf]; exact hl_ell'
          · exact hr_ell'
          · intro u hu; rw [← hnf] at hu
            have := hbagE u hu; rw [hell_bag.1, hell_bag.2] at this; exact this
        · have hj_lt : j < ell := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje
          clear hflatE
          obtain ⟨rootJ, hrootJ_lt, hflatJ, hp_uJ, hl_uJ, hr_uJ, hl_jJ, hr_jJ, hbagJ⟩ := hdone j hj_lt hjk
          wr_set baseJ := st0.nextFree + refGraftLeafCountSum leafCount j
          wr_set kJ := leafCount.getD j 0
          wr_set uExtraJ := baseJ + (kJ - 1)
          have hsum_j_le : refGraftLeafCountSum leafCount j + kJ ≤ used := by
            have hstepJ : refGraftLeafCountSum leafCount (j + 1) = refGraftLeafCountSum leafCount j + kJ := by
              unfold refGraftLeafCountSum
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
              rfl
            rw [← hstepJ]; exact hsum_mono hj_lt
          have hnf_le_cap : stG.nextFree ≤ localCap :=
            le_trans (le_of_eq hnf) (le_trans (Nat.add_le_add_left (le_trans (Nat.le_add_right ..) hsum_le) _) hcap)
          have hnf_le_end : stG.nextFree + k ≤ st0.nextFree + numComps :=
            le_trans (by rw [hnf, Nat.add_assoc]) (Nat.add_le_add_left hsum_le _)
          have hbaseJ_ge : st0.nextFree ≤ baseJ := Nat.le_add_right ..
          have huJ_lt_nf : uExtraJ < stG.nextFree := by
            have : baseJ + kJ ≤ stG.nextFree := by
              rw [hnf, Nat.add_assoc]; exact Nat.add_le_add_left hsum_j_le _
            exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt hjk Nat.zero_lt_one) baseJ) this
          have huJ_lt_cap : uExtraJ < localCap := lt_of_lt_of_le huJ_lt_nf hnf_le_cap
          have huJ_ne_ell : uExtraJ ≠ ell :=
            Nat.ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hell_lt hmX_le_nf0) (le_trans hbaseJ_ge (Nat.le_add_right ..)))
          have hj_lt_nf : j < stG.nextFree :=
            lt_of_lt_of_le (lt_of_lt_of_le (lt_trans hj_lt hell_lt) hmX_le_nf0) (by rw [hnf]; exact Nat.le_add_right ..)
          have hj_lt_cap : j < localCap := lt_of_lt_of_le hj_lt_nf hnf_le_cap
          have huJ_not_walk : uExtraJ ∉ (refGraftWalkLeaf leafNext (leafHead.getD ell 0) k).map
              (fun cid => unitRoot.getD cid 0) := by
            intro hm; rw [hwalk_ell, List.mem_map] at hm
            obtain ⟨cid, hcid, hEq⟩ := hm
            rw [refGraftLeafComps_mem_iff] at hcid
            exact hroots_disj_int cid hcid.1
              ⟨hEq.symm ▸ le_trans hbaseJ_ge (Nat.le_add_right ..),
               hEq.symm ▸ lt_of_lt_of_le huJ_lt_nf (le_trans (Nat.le_add_right ..) hnf_le_end)⟩
          refine ⟨rootJ, hrootJ_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine hflatJ.frame (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
            · rcases hu with huI | huL
              · have hur := Finset.mem_Ico.mp huI
                have hu_lt_nf : u < stG.nextFree := lt_trans hur.2 huJ_lt_nf
                refine hpar_u' u (lt_of_lt_of_le hu_lt_nf hnf_le_cap) ?_ (fun h => Nat.not_le_of_gt hu_lt_nf h.1)
                intro hm; rw [hwalk_ell, List.mem_map] at hm
                obtain ⟨cid, hcid, hEq⟩ := hm; rw [refGraftLeafComps_mem_iff] at hcid
                exact hroots_disj_int cid hcid.1
                  ⟨hEq.symm ▸ le_trans hbaseJ_ge hur.1,
                   hEq.symm ▸ lt_of_lt_of_le hu_lt_nf (le_trans (Nat.le_add_right ..) hnf_le_end)⟩
              · rw [LTree.leaves_map, List.mem_map] at huL
                obtain ⟨cid, hcid, rfl⟩ := huL
                have hcw := refGraftWeightedLTree_leaves_sub _ _ _ cid hcid
                rw [refGraftLeafComps_mem_iff] at hcw
                exact hpar_u' _ (hroots_lt cid hcw.1) (hnot_walk_other cid hcw.1 (hcw.2.symm ▸ hj_lt))
                  (fun h => hroots_disj_int cid hcw.1
                    ⟨le_trans (by rw [hnf]; exact Nat.le_add_right ..) h.1, lt_of_lt_of_le h.2 hnf_le_end⟩)
            · have hur := Finset.mem_Ico.mp hu
              have hu_lt_nf : u < stG.nextFree := lt_trans hur.2 huJ_lt_nf
              have hu_ne_ell : u ≠ ell :=
                Nat.ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hell_lt hmX_le_nf0) (le_trans hbaseJ_ge hur.1))
              exact (hlr_u' u (lt_of_lt_of_le hu_lt_nf hnf_le_cap) hu_ne_ell (fun h => Nat.not_le_of_gt hu_lt_nf h.1)).1
            · have hur := Finset.mem_Ico.mp hu
              have hu_lt_nf : u < stG.nextFree := lt_trans hur.2 huJ_lt_nf
              have hu_ne_ell : u ≠ ell :=
                Nat.ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hell_lt hmX_le_nf0) (le_trans hbaseJ_ge hur.1))
              exact (hlr_u' u (lt_of_lt_of_le hu_lt_nf hnf_le_cap) hu_ne_ell (fun h => Nat.not_le_of_gt hu_lt_nf h.1)).2
          · rw [hpar_u' uExtraJ huJ_lt_cap huJ_not_walk (fun h => Nat.not_le_of_gt huJ_lt_nf h.1)]; exact hp_uJ
          · rw [(hlr_u' uExtraJ huJ_lt_cap huJ_ne_ell (fun h => Nat.not_le_of_gt huJ_lt_nf h.1)).1]; exact hl_uJ
          · rw [(hlr_u' uExtraJ huJ_lt_cap huJ_ne_ell (fun h => Nat.not_le_of_gt huJ_lt_nf h.1)).2]; exact hr_uJ
          · rw [(hlr_u' j hj_lt_cap hje (fun h => Nat.not_le_of_gt hj_lt_nf h.1)).1]; exact hl_jJ
          · rw [(hlr_u' j hj_lt_cap hje (fun h => Nat.not_le_of_gt hj_lt_nf h.1)).2]; exact hr_jJ
          · intro u hu
            have hu_lt_nf : u < stG.nextFree :=
              lt_of_lt_of_le hu.2 (by rw [hnf, Nat.add_assoc]; exact Nat.add_le_add_left hsum_j_le _)
            have h1 := hbag_u' u (lt_of_lt_of_le hu_lt_nf hnf_le_cap) (fun h => Nat.not_le_of_gt hu_lt_nf h.1)
            have h2 := hbagJ u hu
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · intro u hu huR huInt
        clear hflatE
        have hu_not_w : u ∉ (refGraftWalkLeaf leafNext (leafHead.getD ell 0) k).map
            (fun cid => unitRoot.getD cid 0) := by
          intro hm; rw [hwalk_ell, List.mem_map] at hm
          obtain ⟨cid, hcid, hEq⟩ := hm; rw [refGraftLeafComps_mem_iff] at hcid
          exact huR cid hcid.1 (by rw [hcid.2]; exact Nat.lt_succ_self ell) hEq.symm
        have hu_not_hi : ¬ (stG.nextFree ≤ u ∧ u < stG.nextFree + k) := fun h =>
          huInt ⟨le_trans (by rw [hnf]; exact Nat.le_add_right ..) h.1,
                 by rw [hsum_step, ← Nat.add_assoc, ← hnf]; exact h.2⟩
        have hu_not_lo : ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + used) := fun h =>
          huInt ⟨h.1, lt_of_lt_of_le h.2 (by rw [hsum_step]; exact Nat.add_le_add_left (Nat.le_add_right ..) _)⟩
        rw [hpar_u' u hu hu_not_w hu_not_hi]
        exact hpar_u u hu (fun cid hcid htl => huR cid hcid (Nat.lt_succ_of_lt htl)) hu_not_lo
      · intro u hu huJ huInt
        clear hflatE
        have hu_not_hi : ¬ (stG.nextFree ≤ u ∧ u < stG.nextFree + k) := fun h =>
          huInt ⟨le_trans (by rw [hnf]; exact Nat.le_add_right ..) h.1,
                 by rw [hsum_step, ← Nat.add_assoc, ← hnf]; exact h.2⟩
        have hu_not_lo : ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + used) := fun h =>
          huInt ⟨h.1, lt_of_lt_of_le h.2 (by rw [hsum_step]; exact Nat.add_le_add_left (Nat.le_add_right ..) _)⟩
        have h1 := hlr_u' u hu (huJ ell (Nat.lt_succ_self ell) hk) hu_not_hi
        have h2 := hlr_u u hu (fun j hj hjk => huJ j (Nat.lt_succ_of_lt hj) hjk) hu_not_lo
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · intro u hu huInt
        clear hflatE
        have hu_not_hi : ¬ (stG.nextFree ≤ u ∧ u < stG.nextFree + k) := fun h =>
          huInt ⟨le_trans (by rw [hnf]; exact Nat.le_add_right ..) h.1,
                 by rw [hsum_step, ← Nat.add_assoc, ← hnf]; exact h.2⟩
        have hu_not_lo : ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + used) := fun h =>
          huInt ⟨h.1, lt_of_lt_of_le h.2 (by rw [hsum_step]; exact Nat.add_le_add_left (Nat.le_add_right ..) _)⟩
        have h1 := hbag_u' u hu hu_not_hi
        have h2 := hbag_u u hu hu_not_lo
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · have hk0 : k = 0 := by wr_omega
      obtain ⟨hnf, hbc, hbo, hbu, hbi, hbr, hp, hl, hr, hbl, hbf, hdone, hpar_u, hlr_u, hbag_u⟩ := hprev
      have hstep_eq : refGraftBuildWeightedTreesModelU B localCap
          leafHead leafCount leafNext unitWeight unitRoot (ell + 1) st0 =
          refGraftBuildWeightedTreesModelU B localCap
            leafHead leafCount leafNext unitWeight unitRoot ell st0 := by
        show (if 0 < k then _ else _) = _
        rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      dsimp only
      rw [hstep_eq, hsum_step, hk0, Nat.add_zero]
      refine ⟨hnf, hbc, hbo, hbu, hbi, hbr, hp, hl, hr, hbl, hbf, ?_, ?_, ?_, hbag_u⟩
      · intro j hj hjk
        have hne : j ≠ ell := fun he => by subst he; wr_omega
        exact hdone j (by wr_omega) hjk
      · intro u hu huR huInt
        exact hpar_u u hu (fun cid hcid htl => huR cid hcid (by wr_omega)) huInt
      · intro u hu huJ huInt
        exact hlr_u u hu (fun j hj hjk => huJ j (by wr_omega) hjk) huInt

end RefGraftMultiLeafBridge

end MinorDecomp.Dyn
