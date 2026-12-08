module

public import MinorDecomp.Dyn.WramRefineGraftBridge3e

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3b Pure Semantic Bridge (Part 3): Single-Leaf Weighted Tree (`WramRefineGraftBridge3f`)

Combines `refGraftBucketOneLeafModel_props`, `refGraftBuildBucketTreesModel_realizes`,
`refGraftJoinSpineModel_realizes`, and `refGraftFillBagsModel` into
`refGraftBuildOneLeafModel_realizes`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open scoped Classical

/-! ## Section 5: Combined Single-Leaf Bridge (`refGraftBuildOneLeafModel_realizes`) -/

section RefGraftOneLeafBridge

private lemma refGraftFillBagsModel_flatRow_drop {bl base nInt B : ℕ} {srcRow locBL0 dstBag0 : List ℕ}
    (hbl : bl ≤ B) (hsrcL : srcRow.length = B) (hdstL : dstBag0.length = nInt * B) :
    ∀ k ≤ nInt, ∀ i < nInt,
      (flatRow (refGraftFillBagsModel bl base B srcRow k (locBL0, dstBag0)).2 B i).drop bl =
        (flatRow dstBag0 B i).drop bl := by
  intro k hk
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    have hprev := ih (by wr_omega)
    have hlen := (refGraftFillBagsModel_lengths bl base nInt B srcRow locBL0 dstBag0 hbl hsrcL hdstL k (by wr_omega)).2
    intro i hi
    dsimp only [refGraftFillBagsModel]
    wr_set bag := (refGraftFillBagsModel bl base B srcRow k (locBL0, dstBag0)).2
    wr_set rowNew := srcRow.take bl ++ (flatRow bag B k).drop bl
    have hfrk : (flatRow bag B k).length = B := flatRow_length hlen (by wr_omega)
    have hrowNewL : rowNew.length = B := by
      simp only [rowNew, List.length_append, List.length_take, List.length_drop, hsrcL, hfrk]; wr_omega
    have htkL : (bag.take (k * B)).length = k * B := by
      rw [List.length_take, hlen]; exact Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))
    by_cases hik : i = k
    · subst i
      have hflat_k : flatRow (bag.take (k * B) ++ rowNew ++ bag.drop ((k + 1) * B)) B k = rowNew := by
        unfold flatRow
        rw [List.append_assoc, List.drop_append, htkL, List.drop_of_length_le (by wr_omega),
          List.nil_append, Nat.sub_self, List.drop_zero,
          List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
      rw [hflat_k]
      have htk_src : (srcRow.take bl).length = bl := by rw [List.length_take, hsrcL]; wr_omega
      dsimp only [rowNew]
      rw [List.drop_append, List.drop_of_length_le (le_of_eq htk_src), List.nil_append, htk_src,
        Nat.sub_self, List.drop_zero]
      exact hprev k (by wr_omega)
    · have hflat_i : flatRow (bag.take (k * B) ++ rowNew ++ bag.drop ((k + 1) * B)) B i =
          flatRow bag B i := by
        unfold flatRow
        by_cases hilt : i < k
        · have hiB_le : (i + 1) * B ≤ k * B := Nat.mul_le_mul_right B hilt
          have hiB_eq : i * B + B = (i + 1) * B := by ring
          rw [List.append_assoc, List.drop_append]
          have h1 : (bag.take (k * B)).drop (i * B) = (bag.drop (i * B)).take ((k - i) * B) := by
            rw [List.drop_take]; congr 1; rw [Nat.sub_mul]
          rw [htkL, show i * B - k * B = 0 by wr_omega, List.drop_zero]
          rw [List.take_append_of_le_length (by rw [List.length_drop, htkL]; wr_omega)]
          rw [h1, List.take_take, Nat.min_eq_left (by
            have : 1 ≤ k - i := by wr_omega
            have := Nat.mul_le_mul_right B this; wr_omega)]
        · have hge : k + 1 ≤ i := by wr_omega
          have h2 : (bag.take (k * B) ++ rowNew).length = (k + 1) * B := by
            rw [List.length_append, htkL, hrowNewL]; ring
          have h3 : (k + 1) * B ≤ i * B := Nat.mul_le_mul_right B hge
          rw [List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append, h2, List.drop_drop,
            Nat.add_sub_of_le h3]
      rw [hflat_i]; exact hprev i hi

private lemma refGraftFillBagsModel_replace_spec {ell base nInt B localCap : ℕ}
    {locBL locBag : List ℕ}
    (hblL : locBL.length = localCap) (hbfL : locBag.length = localCap * B)
    (hell_lt : ell < localCap) (hbl_ell : locBL.getD ell 0 ≤ B)
    (hcap : base + nInt ≤ localCap)
    (hbag_ell_pad : (flatRow locBag B ell).drop (locBL.getD ell 0) = List.replicate (B - locBL.getD ell 0) 0)
    (hbag_fresh_zero : ∀ u, base ≤ u ∧ u < base + nInt → flatRow locBag B u = List.replicate B 0) :
    let res := refGraftFillBagsModel (locBL.getD ell 0) base B (flatRow locBag B ell) nInt
      (locBL, (locBag.drop (base * B)).take (nInt * B))
    let bag' := refGraftReplaceBagBlock locBag B base nInt res.2
    (∀ u, base ≤ u ∧ u < base + nInt →
      res.1.getD u 0 = locBL.getD ell 0 ∧ flatRow bag' B u = flatRow locBag B ell) ∧
    (∀ u < localCap, ¬ (base ≤ u ∧ u < base + nInt) →
      res.1.getD u 0 = locBL.getD u 0 ∧ flatRow bag' B u = flatRow locBag B u) := by
  have hsrcL : (flatRow locBag B ell).length = B := flatRow_length hbfL hell_lt
  have hdstL : ((locBag.drop (base * B)).take (nInt * B)).length = nInt * B := by
    rw [List.length_take, List.length_drop, hbfL]
    have h1 : (base + nInt) * B ≤ localCap * B := Nat.mul_le_mul_right B hcap
    have h2 : (base + nInt) * B = base * B + nInt * B := Nat.add_mul ..
    wr_omega
  have hfL := refGraftFillBagsModel_lengths (locBL.getD ell 0) base nInt B
    (flatRow locBag B ell) locBL ((locBag.drop (base * B)).take (nInt * B))
    hbl_ell hsrcL hdstL nInt le_rfl
  wr_set res := refGraftFillBagsModel (locBL.getD ell 0) base B (flatRow locBag B ell) nInt
    (locBL, (locBag.drop (base * B)).take (nInt * B))
  have htkL : (locBag.take (base * B)).length = base * B := by
    rw [List.length_take, hbfL]; exact Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))
  constructor
  · intro u hu
    have hbl_get := refGraftFillBagsModel_get_bl (bl := locBL.getD ell 0) (base := base)
      (nInt := nInt) (B := B) (srcRow := flatRow locBag B ell) (locBL0 := locBL)
      (dstBag0 := (locBag.drop (base * B)).take (nInt * B))
      (by rw [hblL]; exact hcap) nInt le_rfl u (by rw [hblL]; wr_omega)
    have hrow_take := refGraftFillBagsModel_flatRow_take (base := base) (locBL0 := locBL)
      hbl_ell hsrcL hdstL nInt le_rfl (u - base) (by wr_omega)
    have hrow_drop := refGraftFillBagsModel_flatRow_drop (base := base) (locBL0 := locBL)
      hbl_ell hsrcL hdstL nInt le_rfl (u - base) (by wr_omega)
    constructor
    · rw [hbl_get]; simp [hu.1, hu.2]
    · have hrep_row : flatRow (refGraftReplaceBagBlock locBag B base nInt res.2) B u =
          flatRow res.2 B (u - base) := by
        unfold refGraftReplaceBagBlock flatRow
        have h2 : u * B = base * B + (u - base) * B := by rw [← Nat.add_mul, Nat.add_sub_of_le hu.1]
        rw [h2, List.append_assoc, List.drop_append, htkL, List.drop_of_length_le (by wr_omega),
          List.nil_append, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by
            rw [hfL.2]; exact Nat.mul_le_mul_right B (by wr_omega))]
        rw [List.take_append_of_le_length (by
          rw [List.length_drop, hfL.2]
          have : (u - base + 1) * B ≤ nInt * B := Nat.mul_le_mul_right B (by wr_omega)
          have : (u - base + 1) * B = (u - base) * B + B := by ring
          wr_omega)]
      have hdst_row : flatRow ((locBag.drop (base * B)).take (nInt * B)) B (u - base) =
          flatRow locBag B u := by
        unfold flatRow
        rw [List.drop_take, List.drop_drop, List.take_take]
        have h1 : base * B + (u - base) * B = u * B := by rw [← Nat.add_mul, Nat.add_sub_of_le hu.1]
        have h2 : B ≤ nInt * B - (u - base) * B := by
          have : (u - base + 1) * B ≤ nInt * B := Nat.mul_le_mul_right B (by wr_omega)
          have : (u - base + 1) * B = (u - base) * B + B := by ring
          wr_omega
        rw [h1, Nat.min_eq_left h2]
      rw [hrep_row, ← List.take_append_drop (locBL.getD ell 0) (flatRow res.2 B (u - base)),
        hrow_take, hrow_drop, hdst_row, hbag_fresh_zero u hu, List.drop_replicate,
        ← hbag_ell_pad, List.take_append_drop]
  · intro u hu huInt
    constructor
    · rw [refGraftFillBagsModel_get_bl (bl := locBL.getD ell 0) (base := base)
        (nInt := nInt) (B := B) (srcRow := flatRow locBag B ell) (locBL0 := locBL)
        (dstBag0 := (locBag.drop (base * B)).take (nInt * B))
        (by rw [hblL]; exact hcap) nInt le_rfl u (by rw [hblL]; exact hu)]
      simp [huInt]
    · unfold refGraftReplaceBagBlock flatRow
      by_cases hlt : u < base
      · have huB_le : (u + 1) * B ≤ base * B := Nat.mul_le_mul_right B hlt
        have hadd : (u + 1) * B = u * B + B := by ring
        rw [List.append_assoc, List.drop_append_of_le_length (by wr_omega),
          List.take_append_of_le_length (by rw [List.length_drop, htkL]; wr_omega),
          List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
      · have hge : base + nInt ≤ u := by wr_omega
        have h2 : (locBag.take (base * B) ++ res.2).length = (base + nInt) * B := by
          rw [List.length_append, htkL, hfL.2, Nat.add_mul]
        have h3 : (base + nInt) * B ≤ u * B := Nat.mul_le_mul_right B hge
        rw [List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append, h2, List.drop_drop,
          Nat.add_sub_of_le h3]

/-- Exact semantic realization of `refGraftBuildOneLeafModel`: builds `refGraftWeightedLTree`
over the `k ≥ 1` units of leaf `ell` using fresh internal nodes `Finset.Ico st.nextFree (st.nextFree + (k - 1))`,
fills their bags with `flatRow st.locBag B ell`, attaches the root as the unique left child of `ell`,
and leaves all other nodes untouched. -/
lemma refGraftBuildOneLeafModel_realizes {ell head k B localCap : ℕ}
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
    (hbag_fresh_zero : ∀ u, st.nextFree ≤ u ∧ u < st.nextFree + (k - 1) → flatRow st.locBag B u = List.replicate B 0)
    (hcap : st.nextFree + (k - 1) ≤ localCap)
    (hwalk_roots_lt : ∀ cid ∈ refGraftWalkLeaf leafNext head k, unitRoot.getD cid 0 < localCap)
    (hwalk_roots_nd : ((refGraftWalkLeaf leafNext head k).map fun cid => unitRoot.getD cid 0).Nodup)
    (hwalk_roots_disj_int : ∀ cid ∈ refGraftWalkLeaf leafNext head k,
      ¬ (st.nextFree ≤ unitRoot.getD cid 0 ∧ unitRoot.getD cid 0 < st.nextFree + (k - 1))) :
    let st' := refGraftBuildOneLeafModel ell head k B localCap leafNext unitWeight unitRoot st
    let walk := refGraftWalkLeaf leafNext head k
    let hne : walk ≠ [] := List.ne_nil_of_length_pos (by rw [refGraftWalkLeaf_length]; wr_omega)
    let lt := (refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map
      (fun cid => unitRoot.getD cid 0)
    ∃ root < localCap,
      st'.nextFree = st.nextFree + (k - 1) ∧
      RefGraftLTreeFlat localCap st'.locPar st'.locLeft st'.locRight lt root ell
        (Finset.Ico st.nextFree (st.nextFree + (k - 1))) ∧
      st'.locLeft.getD ell localCap = root ∧
      st'.locRight.getD ell localCap = localCap ∧
      (∀ u, st.nextFree ≤ u ∧ u < st.nextFree + (k - 1) →
        st'.locBL.getD u 0 = st.locBL.getD ell 0 ∧
        flatRow st'.locBag B u = flatRow st.locBag B ell) ∧
      (∀ u < localCap, u ∉ walk.map (fun cid => unitRoot.getD cid 0) →
        ¬ (st.nextFree ≤ u ∧ u < st.nextFree + (k - 1)) →
        st'.locPar.getD u localCap = st.locPar.getD u localCap) ∧
      (∀ u < localCap, u ≠ ell → ¬ (st.nextFree ≤ u ∧ u < st.nextFree + (k - 1)) →
        st'.locLeft.getD u localCap = st.locLeft.getD u localCap ∧
        st'.locRight.getD u localCap = st.locRight.getD u localCap) ∧
      (∀ u < localCap, ¬ (st.nextFree ≤ u ∧ u < st.nextFree + (k - 1)) →
        st'.locBL.getD u 0 = st.locBL.getD u 0 ∧
        flatRow st'.locBag B u = flatRow st.locBag B u) := by
  wr_set walk := refGraftWalkLeaf leafNext head k
  have hwalk_len : walk.length = k := refGraftWalkLeaf_length leafNext head k
  have hne : walk ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hbkt := refGraftBucketOneLeafModel_props (unitWeight := unitWeight) hk1 hbcL hboL hbuL hbiL hwalk_roots_lt
  obtain ⟨hCk, hbc_len, hbo_len, hbu_len, hbi_len, hbc_sum, hbc_spec, hbc_lt⟩ := hbkt
  wr_set bkt := refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
    st.bCount st.bOff st.bCur st.bItems
  wr_set Ck := bkt.1
  wr_set Q := bkt.2.1
  wr_set bc := bkt.2.2.1
  wr_set bo := bkt.2.2.2.1
  wr_set bItems := bkt.2.2.2.2.2
  have hQ_eq : Q = (walk.map fun cid => unitWeight.getD cid 0).sum := rfl
  have hslice_mem : ∀ b ≤ Ck, ∀ x ∈ (bItems.drop (bo.getD b 0)).take (bc.getD b 0),
      ∃ cid ∈ walk, refGraftCappedBucket k Q (unitWeight.getD cid 0) = b ∧ unitRoot.getD cid 0 = x := by
    intro b hb x hx
    rw [(hbc_spec b hb).2.2, List.mem_map] at hx
    obtain ⟨cid, hcid_f, hrx⟩ := hx
    rw [List.mem_filter] at hcid_f
    exact ⟨cid, hcid_f.1, of_decide_eq_true hcid_f.2, hrx⟩
  have hslice_nd : ∀ b < Ck + 1, ((bItems.drop (bo.getD b 0)).take (bc.getD b 0)).Nodup := by
    intro b hb
    rw [(hbc_spec b (by wr_omega)).2.2]
    exact List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hwalk_roots_nd
  have hslice_disj_b : ∀ b1 < Ck + 1, ∀ b2 < Ck + 1, b1 ≠ b2 →
      ∀ x ∈ (bItems.drop (bo.getD b1 0)).take (bc.getD b1 0),
        x ∉ (bItems.drop (bo.getD b2 0)).take (bc.getD b2 0) := by
    intro b1 hb1 b2 hb2 hne12 x hx1 hx2
    obtain ⟨c1, hc1, hcb1, hr1⟩ := hslice_mem b1 (by wr_omega) x hx1
    obtain ⟨c2, hc2, hcb2, hr2⟩ := hslice_mem b2 (by wr_omega) x hx2
    have hc_eq : c1 = c2 := by
      have h1 : c1 ∈ walk := hc1; have h2 : c2 ∈ walk := hc2
      rw [List.mem_iff_getElem] at h1 h2
      obtain ⟨i1, hi1, rfl⟩ := h1; obtain ⟨i2, hi2, rfl⟩ := h2
      have hget : (walk.map fun cid => unitRoot.getD cid 0)[i1]'(by simp; exact hi1) =
          (walk.map fun cid => unitRoot.getD cid 0)[i2]'(by simp; exact hi2) := by
        simp only [List.getElem_map]; exact hr1.trans hr2.symm
      have hi_eq := (List.Nodup.getElem_inj_iff hwalk_roots_nd).mp hget
      congr 1
    subst hc_eq; exact hne12 (hcb1.symm.trans hcb2)
  have hslice_disj_int : ∀ b < Ck + 1, ∀ x ∈ (bItems.drop (bo.getD b 0)).take (bc.getD b 0),
      ¬ (st.nextFree ≤ x ∧ x < st.nextFree + (((List.range (Ck + 1)).map fun j => bc.getD j 0).sum - 1)) := by
    intro b hb x hx
    rw [hbc_sum]
    obtain ⟨cid, hcid, _, rfl⟩ := hslice_mem b (by wr_omega) x hx
    exact hwalk_roots_disj_int cid hcid
  -- Step 1: refGraftBuildBucketTreesModel
  have hbt_props := refGraftBuildBucketTreesModel_props localCap bc bo bItems st.nextFree
    st.bRoots st.locPar st.locLeft st.locRight (Ck + 1)
  have hbt_real := refGraftBuildBucketTreesModel_realizes (by rw [hCk]; exact hbrL)
    hpL hlL hrL (by rw [hbc_sum]; exact hcap)
    (fun b hb => le_trans (hbc_spec b (by wr_omega)).2.1 (by rw [hbi_len]; exact hbiL))
    (fun b hb => hbc_lt b (by wr_omega))
    hslice_nd hslice_disj_b hslice_disj_int (Ck + 1) le_rfl
  obtain ⟨hnNE_eq, ⟨intsL, hintsL_len, hbt_flat, hbt_disj_i, hbt_sub, hbt_cov⟩, hbt_par_unt, hbt_lr_unt⟩ := hbt_real
  wr_set bt := refGraftBuildBucketTreesModel localCap bc bo bItems (Ck + 1)
    (0, st.nextFree, st.bRoots, st.locPar, st.locLeft, st.locRight)
  wr_set trees : List (LTree ℕ) := (List.range (Ck + 1)).filterMap fun b =>
    let ls := (bItems.drop (bo.getD b 0)).take (bc.getD b 0)
    if h : ls = [] then none else some (refGraftHeapLTree ls h)
  have hnNE_pos : 0 < bt.1 := refGraftBuildBucketTreesModel_nNE_pos (by rw [hbc_sum]; wr_omega)
  have htrees_ne : trees ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hsp_base_eq : st.nextFree + (k - bt.1) = bt.2.1 := by
    have h1 := hbt_props.2.1; have h2 := hbt_props.2.2.1; rw [hbc_sum] at h1; wr_omega
  have hbt_leaves_eq : ∀ j (hj : j < trees.length),
      ∃ b < Ck + 1, ∀ x, x ∈ (trees[j]'hj).leaves ↔ x ∈ (bItems.drop (bo.getD b 0)).take (bc.getD b 0) := by
    intro j hj
    have hmem : trees[j]'hj ∈ trees := List.getElem_mem hj
    rw [List.mem_filterMap] at hmem
    obtain ⟨b, hb_r, hb_eq⟩ := hmem
    have hb_lt : b < Ck + 1 := List.mem_range.mp hb_r
    dsimp only at hb_eq
    split_ifs at hb_eq with hne_b
    injection hb_eq with ht_eq
    exact ⟨b, hb_lt, fun x => by rw [← ht_eq]; exact (refGraftHeapLTree_leaves_perm _ hne_b).mem_iff⟩
  have hbt_leaves_inj : ∀ j1 (h1 : j1 < trees.length), ∀ j2 (h2 : j2 < trees.length), j1 ≠ j2 →
      ∀ x ∈ (trees[j1]'h1).leaves, x ∉ (trees[j2]'h2).leaves := by
    -- Distinct filterMap positions come from distinct buckets in List.range (Ck + 1)
    have hpos_b : ∀ (l : List ℕ) (f : ℕ → Option (LTree ℕ)), l.Nodup →
        (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ ta tb, f a = some ta → f b = some tb →
          ∀ x ∈ ta.leaves, x ∉ tb.leaves) →
        ∀ j1 (h1 : j1 < (l.filterMap f).length), ∀ j2 (h2 : j2 < (l.filterMap f).length), j1 ≠ j2 →
          ∀ x ∈ ((l.filterMap f)[j1]'h1).leaves, x ∉ ((l.filterMap f)[j2]'h2).leaves := by
      intro l f; induction l with
      | nil => intro _ _ _ h1; simp at h1
      | cons a rest ihl =>
        intro hnd_l hdisj_f
        rw [List.nodup_cons] at hnd_l
        dsimp only [List.filterMap]
        cases hfa : f a with
        | none =>
          exact ihl hnd_l.2 fun u hu v hv huv => hdisj_f u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) huv
        | some ta =>
          intro j1 h1 j2 h2 hne12 x hx1 hx2
          cases j1 with
          | zero =>
            cases j2 with
            | zero => exact hne12 rfl
            | succ j2' =>
              simp only [List.getElem_cons_zero] at hx1
              simp only [List.getElem_cons_succ] at hx2
              have hm2 : (rest.filterMap f)[j2']'(by simp at h2; wr_omega) ∈ rest.filterMap f := List.getElem_mem _
              rw [List.mem_filterMap] at hm2
              obtain ⟨b, hb, hfb⟩ := hm2
              exact hdisj_f a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)
                (fun he => hnd_l.1 (he ▸ hb)) ta _ hfa hfb x hx1 hx2
          | succ j1' =>
            cases j2 with
            | zero =>
              simp only [List.getElem_cons_succ] at hx1
              simp only [List.getElem_cons_zero] at hx2
              have hm1 : (rest.filterMap f)[j1']'(by simp at h1; wr_omega) ∈ rest.filterMap f := List.getElem_mem _
              rw [List.mem_filterMap] at hm1
              obtain ⟨b, hb, hfb⟩ := hm1
              exact hdisj_f b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..)
                (fun he => hnd_l.1 (he ▸ hb)) _ ta hfb hfa x hx1 hx2
            | succ j2' =>
              simp only [List.getElem_cons_succ] at hx1 hx2
              exact ihl hnd_l.2
                (fun u hu v hv huv => hdisj_f u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) huv)
                j1' (by simp at h1; wr_omega) j2' (by simp at h2; wr_omega) (by wr_omega) x hx1 hx2
    refine hpos_b (List.range (Ck + 1)) _ List.nodup_range ?_
    intro b1 hb1 b2 hb2 hne12 t1 t2 hf1 hf2 x hx1 hx2
    have hb1' := List.mem_range.mp hb1; have hb2' := List.mem_range.mp hb2
    dsimp only at hf1 hf2
    split_ifs at hf1 with h1; injection hf1 with ht1
    split_ifs at hf2 with h2; injection hf2 with ht2
    rw [← ht1] at hx1; rw [← ht2] at hx2
    exact hslice_disj_b b1 hb1' b2 hb2' hne12 x
      ((refGraftHeapLTree_leaves_perm _ h1).mem_iff.mp hx1)
      ((refGraftHeapLTree_leaves_perm _ h2).mem_iff.mp hx2)
  -- Step 2: refGraftJoinSpineModel
  have hbt_nf_le : bt.2.1 ≤ st.nextFree + (k - 1) := by
    have := hbt_props.2.1; rw [hbc_sum] at this; wr_omega
  have hsp_cap : bt.2.1 + (bt.1 - 1) ≤ localCap := by
    have := hbt_props.2.1; have := hbt_props.2.2.1; rw [hbc_sum] at *; wr_omega
  have hsp_end : bt.2.1 + (bt.1 - 1) = st.nextFree + (k - 1) := by
    have := hbt_props.2.1; have := hbt_props.2.2.1; rw [hbc_sum] at *; wr_omega
  have hsp_real := refGraftJoinSpineModel_realizes htrees_ne hnNE_eq hintsL_len
    (hbt_props.2.2.2.2.1.trans hpL) (hbt_props.2.2.2.2.2.1.trans hlL) (hbt_props.2.2.2.2.2.2.trans hrL)
    hsp_cap hbt_flat hbt_disj_i
    (fun j hj u hu => by
      obtain ⟨b, hb, hle⟩ := hbt_leaves_eq j hj
      have hur := hbt_sub j hj u hu
      exact fun hm => hslice_disj_int b hb u ((hle u).mp hm) ⟨hur.1, by rw [hbc_sum]; wr_omega⟩)
    hbt_leaves_inj
    (fun j1 h1 j2 h2 u hu => by
      obtain ⟨b, hb, hle⟩ := hbt_leaves_eq j2 h2
      have hur := hbt_sub j1 h1 u hu
      exact fun hm => hslice_disj_int b hb u ((hle u).mp hm) ⟨hur.1, by rw [hbc_sum]; wr_omega⟩)
    (fun j hj u hu h => by have := hbt_sub j hj u hu; wr_omega)
    (fun j hj x hx h => by
      obtain ⟨b, hb, hle⟩ := hbt_leaves_eq j hj
      exact hslice_disj_int b hb x ((hle x).mp hx) ⟨le_trans hbt_props.2.2.1 h.1, by rw [hbc_sum]; wr_omega⟩)
  have hsp_lens := refGraftJoinSpineModel_lengths bt.1 bt.2.1 localCap bt.2.2.1 bt.2.2.2.1 bt.2.2.2.2.1 bt.2.2.2.2.2
  wr_set sp := refGraftJoinSpineModel bt.1 bt.2.1 localCap bt.2.2.1 bt.2.2.2.1 bt.2.2.2.2.1 bt.2.2.2.2.2
  have hallInts_eq : intsL.foldr (· ∪ ·) ∅ ∪ Finset.Ico bt.2.1 (bt.2.1 + (bt.1 - 1)) =
      Finset.Ico st.nextFree (st.nextFree + (k - 1)) := by
    have hmem_fold : ∀ {l : List (Finset ℕ)} {u : ℕ}, u ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, u ∈ s := by
      intro l u; induction l with | nil => simp | cons a t ihl => simp [ihl]
    ext u; rw [Finset.mem_union, hmem_fold, Finset.mem_Ico, Finset.mem_Ico]
    constructor
    · rintro (⟨s, hs, hus⟩ | ⟨h1, h2⟩)
      · rw [List.mem_iff_getElem] at hs; obtain ⟨j, hj, rfl⟩ := hs
        have := hbt_sub j (by wr_omega) u hus; wr_omega
      · exact ⟨le_trans hbt_props.2.2.1 h1, by wr_omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : u < bt.2.1
      · left; obtain ⟨j, hj, huj⟩ := hbt_cov u ⟨h1, hlt⟩
        exact ⟨intsL[j]'(by wr_omega), List.getElem_mem _, huj⟩
      · right; wr_omega
  -- Identify `trees` with `(refGraftWeightedLTree ...).map (fun cid => unitRoot.getD cid 0)`
  have hlt_eq : (refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map
      (fun cid => unitRoot.getD cid 0) = refGraftJoinSpine trees htrees_ne := by
    unfold refGraftWeightedLTree
    wr_set nonEmptyW := (List.range (LTree.ceilLog2 walk.length + 1)).filterMap fun b =>
      if h : (walk.filter fun cid => decide (refGraftCappedBucket walk.length Q (unitWeight.getD cid 0) = b)) = [] then none
      else some (refGraftHeapLTree (walk.filter fun cid => decide (refGraftCappedBucket walk.length Q (unitWeight.getD cid 0) = b)) h)
    have hmap_trees : nonEmptyW.map (LTree.map fun cid => unitRoot.getD cid 0) = trees := by
      dsimp only [nonEmptyW, trees]
      rw [hwalk_len, ← hCk, List.map_filterMap]
      refine List.filterMap_congr fun b hb => ?_
      have hb_le : b ≤ Ck := by have := List.mem_range.mp hb; wr_omega
      have hfilt := (hbc_spec b hb_le).2.2
      by_cases hnil : (walk.filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)) = []
      · have hnil' : (bItems.drop (bo.getD b 0)).take (bc.getD b 0) = [] := by rw [hfilt, hnil]; rfl
        simp only [hnil, hnil', ↓reduceDIte, Option.map_none]
      · have hnil' : (bItems.drop (bo.getD b 0)).take (bc.getD b 0) ≠ [] := by
          rw [hfilt]; exact fun h => hnil (List.map_eq_nil_iff.mp h)
        simp only [hnil, hnil', ↓reduceDIte, Option.map_some]
        congr 1
        rw [refGraftHeapLTree_map]
        have hcongr : ∀ (l1 l2 : List ℕ) (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 →
            refGraftHeapLTree l1 h1 = refGraftHeapLTree l2 h2 := by
          intro l1 l2 h1 h2 heq; subst heq; rfl
        exact hcongr _ _ _ _ hfilt.symm
    have hneW : nonEmptyW ≠ [] := by
      intro h0; rw [h0] at hmap_trees; exact htrees_ne hmap_trees.symm
    change (if hneT : nonEmptyW = [] then LTree.leaf (walk.head hne) else refGraftJoinSpine nonEmptyW hneT).map
      (fun cid => unitRoot.getD cid 0) = _
    rw [dite_eq_right hneW, refGraftJoinSpine_map]
    have hcongr : ∀ (l1 l2 : List (LTree ℕ)) (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 →
        refGraftJoinSpine l1 h1 = refGraftJoinSpine l2 h2 := by
      intro l1 l2 h1 h2 heq; subst heq; rfl
    exact hcongr _ _ _ _ hmap_trees
  have hsp_flat : RefGraftLTreeFlat localCap sp.2.1 sp.2.2.1 sp.2.2.2
      ((refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map fun cid => unitRoot.getD cid 0)
      sp.1 localCap (Finset.Ico st.nextFree (st.nextFree + (k - 1))) := by
    rw [hlt_eq, ← hallInts_eq]; exact hsp_real.1
  -- Step 3: Attach sp.1 under ell, and fill bags for [st.nextFree, st.nextFree + (k - 1))
  have hsp_pL : sp.2.1.length = localCap := hsp_lens.1.trans (hbt_props.2.2.2.2.1.trans hpL)
  have hsp_lL : sp.2.2.1.length = localCap := hsp_lens.2.1.trans (hbt_props.2.2.2.2.2.1.trans hlL)
  have hsp_rL : sp.2.2.2.length = localCap := hsp_lens.2.2.trans (hbt_props.2.2.2.2.2.2.trans hrL)
  have hell_lt_cap : ell < localCap := lt_of_lt_of_le hell_lt (by wr_omega)
  have hell_unt_sp : sp.2.2.1.getD ell localCap = localCap ∧ sp.2.2.2.getD ell localCap = localCap := by
    have h1 := hsp_real.2.2 ell hell_lt_cap (fun h => by have := hbt_props.2.2.1; wr_omega)
    have h2 := hbt_lr_unt ell hell_lt_cap (fun h => by wr_omega)
    exact ⟨h1.1.trans (h2.1.trans hell_leaf.1), h1.2.trans (h2.2.trans hell_leaf.2)⟩
  have hlt_leaves_sub : ∀ x ∈ ((refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map
      fun cid => unitRoot.getD cid 0).leaves, x ∈ walk.map (fun cid => unitRoot.getD cid 0) := by
    intro x hx
    rw [hlt_eq] at hx
    have hsp_l : ∀ (l : List (LTree ℕ)) (h : l ≠ []), x ∈ (refGraftJoinSpine l h).leaves →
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
    obtain ⟨t, ht, hxt⟩ := hsp_l trees htrees_ne hx
    rw [List.mem_iff_getElem] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    obtain ⟨b, hb, hle⟩ := hbt_leaves_eq j hj
    obtain ⟨cid, hcid, _, hreq⟩ := hslice_mem b (by wr_omega) x ((hle x).mp hxt)
    exact List.mem_map.mpr ⟨cid, hcid, hreq⟩
  have hdisj_il_final : ∀ u ∈ Finset.Ico st.nextFree (st.nextFree + (k - 1)),
      u ∉ ((refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map
        fun cid => unitRoot.getD cid 0).leaves := by
    intro u hu hm
    have hmem := hlt_leaves_sub u hm
    rw [List.mem_map] at hmem
    obtain ⟨cid, hcid_w, rfl⟩ := hmem
    exact hwalk_roots_disj_int cid hcid_w (Finset.mem_Ico.mp hu)
  have hrep_ell := hsp_flat.reparent hsp_pL hdisj_il_final (newPar := ell)
  have hflat_final : RefGraftLTreeFlat localCap (sp.2.1.set sp.1 ell)
      (sp.2.2.1.set ell sp.1) sp.2.2.2
      ((refGraftWeightedLTree (fun cid => unitWeight.getD cid 0) walk hne).map fun cid => unitRoot.getD cid 0)
      sp.1 ell (Finset.Ico st.nextFree (st.nextFree + (k - 1))) := by
    refine hrep_ell.frame (fun _ _ => rfl) (fun u hu => ?_) (fun _ _ => rfl)
    have hu_rng := Finset.mem_Ico.mp hu
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hsp_lL]; wr_omega),
      List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hsp_lL]; wr_omega)]
  -- Connect to refGraftBuildOneLeafModel
  let st' := refGraftBuildOneLeafModel ell head k B localCap leafNext unitWeight unitRoot st
  have hst'_parts : st'.nextFree = st.nextFree + (k - 1) ∧
      st'.locPar = sp.2.1.set sp.1 ell ∧
      st'.locLeft = sp.2.2.1.set ell sp.1 ∧
      st'.locRight = sp.2.2.2 ∧
      st'.locBL = (if 1 < k then (refGraftFillBagsModel (st.locBL.getD ell 0) st.nextFree B
        (flatRow st.locBag B ell) (k - 1)
        (st.locBL, (st.locBag.drop (st.nextFree * B)).take ((k - 1) * B))).1 else st.locBL) ∧
      st'.locBag = (if 1 < k then refGraftReplaceBagBlock st.locBag B st.nextFree (k - 1)
        (refGraftFillBagsModel (st.locBL.getD ell 0) st.nextFree B
          (flatRow st.locBag B ell) (k - 1)
          (st.locBL, (st.locBag.drop (st.nextFree * B)).take ((k - 1) * B))).2 else st.locBag) := by
    dsimp only [st', refGraftBuildOneLeafModel]
    have hsp_eq : refGraftJoinSpineModel bt.1 (st.nextFree + (k - bt.1)) localCap
        bt.2.2.1 bt.2.2.2.1 bt.2.2.2.2.1 bt.2.2.2.2.2 = sp := by
      dsimp only [sp]; rw [hsp_base_eq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp_eq]
    · rw [hsp_eq, ite_eq_left_iff.mpr fun h => absurd hell_unt_sp.1 h]
    · rw [hsp_eq, ite_eq_left_iff.mpr fun h => absurd hell_unt_sp.1 h]
    · split_ifs <;> rfl
    · split_ifs <;> rfl
  refine ⟨sp.1, hsp_flat.root_lt, hst'_parts.1,
    by rw [hst'_parts.2.1, hst'_parts.2.2.1, hst'_parts.2.2.2.1]; exact hflat_final,
    by rw [hst'_parts.2.2.1, List.getD_eq_getElem _ _ (by rw [List.length_set, hsp_lL]; exact hell_lt_cap),
         List.getElem_set_self],
    by rw [hst'_parts.2.2.2.1]; exact hell_unt_sp.2, ?_, ?_, ?_, ?_⟩
  · -- Fresh bags [st.nextFree, st.nextFree + (k - 1))
    intro u hu
    have h1k : 1 < k := by wr_omega
    rw [hst'_parts.2.2.2.2.1, hst'_parts.2.2.2.2.2,
      ite_eq_left_iff.mpr (fun h => absurd h1k h), ite_eq_left_iff.mpr (fun h => absurd h1k h)]
    exact (refGraftFillBagsModel_replace_spec hblL hbfL hell_lt_cap hbl_ell hcap
      hbag_ell_pad hbag_fresh_zero).1 u hu
  · -- Untouched locPar
    intro u hu huW huInt
    have hu_ne_sp : u ≠ sp.1 := by
      intro he; subst he
      rcases hsp_flat.root_mem_or_leaf with hm | hl
      · exact huInt (Finset.mem_Ico.mp hm)
      · exact huW (hlt_leaves_sub _ hl)
    have hu_not_br : ∀ j < bt.1, u ≠ bt.2.2.1.getD j 0 := by
      intro j hj he
      rcases (hbt_flat j (by wr_omega)).root_mem_or_leaf with hm | hl
      · have := hbt_sub j (by wr_omega) _ hm; exact huInt ⟨by wr_omega, by wr_omega⟩
      · obtain ⟨b, hb, hle⟩ := hbt_leaves_eq j (by wr_omega)
        obtain ⟨cid, hcid, _, hreq⟩ := hslice_mem b (by wr_omega) _ ((hle _).mp hl)
        exact huW (List.mem_map.mpr ⟨cid, hcid, hreq.trans he.symm⟩)
    have hu_not_sp : ¬ (bt.2.1 ≤ u ∧ u < bt.2.1 + (bt.1 - 1)) := fun h =>
      huInt ⟨le_trans hbt_props.2.2.1 h.1, by wr_omega⟩
    have hu_not_b : ∀ b < Ck + 1, u ∉ (bItems.drop (bo.getD b 0)).take (bc.getD b 0) := fun b hb hm => by
      obtain ⟨cid, hcid, _, hreq⟩ := hslice_mem b (by wr_omega) u hm
      exact huW (List.mem_map.mpr ⟨cid, hcid, hreq⟩)
    rw [hst'_parts.2.1, List.getD_eq_getElem _ _ (by rw [List.length_set, hsp_pL]; exact hu),
      List.getElem_set_ne hu_ne_sp.symm, ← List.getD_eq_getElem _ _ (by rw [hsp_pL]; exact hu),
      hsp_real.2.1 u hu hu_not_br hu_not_sp,
      hbt_par_unt u hu hu_not_b (fun h => huInt ⟨h.1, by wr_omega⟩)]
  · -- Untouched locLeft / locRight
    intro u hu huEll huInt
    have hu_not_sp : ¬ (bt.2.1 ≤ u ∧ u < bt.2.1 + (bt.1 - 1)) := fun h =>
      huInt ⟨le_trans hbt_props.2.2.1 h.1, by wr_omega⟩
    have hsp_lr := hsp_real.2.2 u hu hu_not_sp
    have hbt_lr := hbt_lr_unt u hu (fun h => huInt ⟨h.1, by wr_omega⟩)
    rw [hst'_parts.2.2.1, hst'_parts.2.2.2.1,
      List.getD_eq_getElem _ _ (by rw [List.length_set, hsp_lL]; exact hu),
      List.getElem_set_ne huEll.symm, ← List.getD_eq_getElem _ _ (by rw [hsp_lL]; exact hu)]
    exact ⟨hsp_lr.1.trans hbt_lr.1, hsp_lr.2.trans hbt_lr.2⟩
  · -- Untouched locBL / locBag
    intro u hu huInt
    rw [hst'_parts.2.2.2.2.1, hst'_parts.2.2.2.2.2]
    by_cases h1k : 1 < k
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1k h), ite_eq_left_iff.mpr (fun h => absurd h1k h)]
      exact (refGraftFillBagsModel_replace_spec hblL hbfL hell_lt_cap hbl_ell hcap
        hbag_ell_pad hbag_fresh_zero).2 u hu huInt
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1k), ite_eq_right_iff.mpr (fun h => absurd h h1k)]
      exact ⟨rfl, rfl⟩

end RefGraftOneLeafBridge

end MinorDecomp.Dyn
