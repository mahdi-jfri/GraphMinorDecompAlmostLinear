module

public import MinorDecomp.Dyn.WramRefineGraftTree1
public import MinorDecomp.Dyn.WramRefineGraftLTree
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 3b-1 (Log Table, Leaf Grouping, Bag Fill, Bucketing)

Word-RAM subroutines for the first half of Phase 3b of `refGraftComponents` (weighted-tree
construction for every leaf `ℓ < mX` of the expanded tree `D_X`, following `[Dyn2023, Lemma 5.13]`
via `refGraftWeightedLTree` from `WramRefineGraftLTree.lean`):

1. `refGraftZeroRange`: zeroes `arr[0..len)` in `O(len + 1)` time.
2. `refGraftBuildLogTbl`: fills `logTbl[x] = Nat.log 2 x` for `x < n` (`n ≥ 2`) in `O(n + 1)` time.
3. `refGraftGroupByLeaf`: links each component `cid < numComps` into the singly-linked list
   `leafHead[ℓ]` / `leafNext[cid]` / `leafCount[ℓ]` of its target leaf `ℓ = targetLeaf[cid]`
   in `O(numComps + 1)` time.
4. `refGraftFillBags`: copies `bl` and `srcRow[0..bl)` into `nInt` consecutive fresh internal nodes
   `base .. base + nInt - 1` of `(locBL, locBagDst)` in `O(nInt * (bl + 1) + 1)` time.
5. `refGraftSumWalkModel`: the pure model of the walk over the `k` units of a leaf's linked list
   that sums their weights to `Q`.
6. `refGraftBucketCountModel`, `refGraftBucketPrefix`, and `refGraftBucketScatterModel`:
   partition a leaf's `k` unit roots by capped bucket `refGraftCappedBucket k Q w ∈ {0 .. C_k}`
   into contiguous slices of `bItems[0..k)`. The Word-RAM step `refGraftBucketPrefix` computes
   the offsets of the slices.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### 1. `refGraftZeroRange` -/

/-- Sets `arr[0..len) := 0` in `O(len + 1)` time. -/
wram_def refGraftZeroRange (len, pArr) {
  i := 0
  while i < len {
    mem[pArr + i] := 0
    i := i + 1
  }
  return 0
}

/-- Pure model of `refGraftZeroRange` after `k` steps. -/
def refGraftZeroRangeModel (arr0 : List ℕ) : ℕ → List ℕ
  | 0 => arr0
  | k + 1 => (refGraftZeroRangeModel arr0 k).set k 0

lemma refGraftZeroRangeModel_length (arr0 : List ℕ) (k : ℕ) :
    (refGraftZeroRangeModel arr0 k).length = arr0.length := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [refGraftZeroRangeModel]; rw [List.length_set, ih]

lemma refGraftZeroRangeModel_eq (arr0 : List ℕ) (k : ℕ) (hk : k ≤ arr0.length) :
    refGraftZeroRangeModel arr0 k = List.replicate k 0 ++ arr0.drop k := by
  induction k with
  | zero => simp [refGraftZeroRangeModel]
  | succ k ih =>
    have hprev := ih (by wr_omega)
    dsimp only [refGraftZeroRangeModel]; rw [hprev]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_replicate, List.length_drop]; wr_omega
    · intro j hj1 hj2
      rw [List.getElem_set]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]
        rw [List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate]
      · simp only [Ne.symm hjk, ↓reduceIte]
        by_cases hlt : j < k
        · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_replicate, List.getElem_replicate]
        · have hgt : k + 1 ≤ j := by wr_omega
          rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
            List.getElem_drop, List.getElem_drop]
          simp only [List.length_replicate]
          congr 1; wr_omega

def refGraftZeroRangeSpec (ws : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (len, arr) args =>
    ⨆ (pArr : ℕ),
      ⌜args = [len, pArr] ∧ len ≤ arr.length ∧ len + 16 < 2 ^ ws⌝ *
      Assn.list pArr arr
  post := fun (len, arr) args o =>
    ⨆ (pArr : ℕ),
      ⌜args = [len, pArr] ∧ o = 0⌝ *
      Assn.list pArr (List.replicate len 0 ++ arr.drop len)

private irreducible_def RefGraftZeroRangeInv (len : ℕ) (arr0 : List ℕ)
    (i : ℕ) (arrCur : List ℕ) : Prop :=
  i ≤ len ∧ arrCur = refGraftZeroRangeModel arr0 i

set_option maxHeartbeats 400000 in
theorem refGraftZeroRange_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftZeroRange) :
    Meets ws prog f ((refGraftZeroRangeSpec ws).withCost fun (len, _) _ => 25 * len + 25) := by
  sep_enter ⟨len, arr⟩ with hlen hws
  sep_words
  have hp_end : 0 < arr.length → pArr + arr.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ =>
    (⟨[len, pArr, st.1],
      RefGraftZeroRangeInv len arr st.1 st.2,
      25 * (len - st.1) + 12,
      [Assn.list pArr st.2]⟩ : SInv))
    (fun st => len - st.1)
    from (0, arr)
    with ⟨i, arrCur⟩
  · rw [RefGraftZeroRangeInv_def] at hinv
    rcases hinv with ⟨hi_le, harr_eq⟩
    have hi_lt : i < len := by wr_omega
    have harr_len : arrCur.length = arr.length := by rw [harr_eq, refGraftZeroRangeModel_length]
    have hp_i : pArr + i < 2 ^ ws := by have := hp_end (by wr_omega); wr_omega
    sep_step -- mem[pArr + i] := 0
    have hinv' : RefGraftZeroRangeInv len arr (i + 1) (arrCur.set i 0) := by
      rw [RefGraftZeroRangeInv_def]; dsimp only [refGraftZeroRangeModel]
      rw [← harr_eq]; exact ⟨by wr_omega, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftZeroRangeInv_def] at hinv
    rcases hinv with ⟨hi_le, harr_eq⟩
    have hi_eq : i = len := by wr_omega
    subst i
    rw [refGraftZeroRangeModel_eq arr len hlen] at harr_eq
    subst harr_eq
    sep_step -- return 0
  · rw [RefGraftZeroRangeInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 2. `refGraftBuildLogTbl` -/

/-- Exact floor-log2 table `[Nat.log 2 0, Nat.log 2 1, ..., Nat.log 2 (n - 1)]`. -/
def refGraftLogTblList (n : ℕ) : List ℕ :=
  (List.range n).map (Nat.log 2)

lemma refGraftLogTblList_length (n : ℕ) : (refGraftLogTblList n).length = n := by
  simp [refGraftLogTblList]

lemma refGraftLogTblList_getD {n x : ℕ} (hx : x < n) :
    (refGraftLogTblList n).getD x 0 = Nat.log 2 x := by
  rw [List.getD_eq_getElem _ _ (by simp [refGraftLogTblList, hx])]
  simp [refGraftLogTblList]

/-- Precomputes `logTbl[x] = Nat.log 2 x` for all `0 ≤ x < n` (`n ≥ 2`) in `O(n + 1)` time. -/
wram_def refGraftBuildLogTbl (n, pLogTbl) {
  mem[pLogTbl + 0] := 0
  mem[pLogTbl + 1] := 0
  x := 2
  while x < n {
    half := x >>> 1
    v := mem[pLogTbl + half]
    mem[pLogTbl + x] := v + 1
    x := x + 1
  }
  return 0
}

def refGraftBuildLogTblSpec (ws : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, tbl0) args =>
    ⨆ (pLogTbl : ℕ),
      ⌜args = [n, pLogTbl] ∧ 2 ≤ n ∧ tbl0.length = n ∧ n + 16 < 2 ^ ws⌝ *
      Assn.list pLogTbl tbl0
  post := fun (n, _) args o =>
    ⨆ (pLogTbl : ℕ),
      ⌜args = [n, pLogTbl] ∧ o = 0⌝ *
      Assn.list pLogTbl (refGraftLogTblList n)

private irreducible_def RefGraftLogTblInv (n : ℕ) (x : ℕ) (tbl : List ℕ) : Prop :=
  2 ≤ x ∧ x ≤ n ∧ tbl.length = n ∧ ∀ j < x, tbl.getD j 0 = Nat.log 2 j

set_option maxHeartbeats 400000 in
theorem refGraftBuildLogTbl_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBuildLogTbl) :
    Meets ws prog f ((refGraftBuildLogTblSpec ws).withCost fun (n, _) _ => 45 * n + 35) := by
  sep_enter ⟨n, tbl0⟩ with hn2 hlen hws
  sep_words
  have hp_end : pLogTbl + tbl0.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by wr_omega))
  have hp0 : pLogTbl + 0 < 2 ^ ws := by wr_omega
  have hp1 : pLogTbl + 1 < 2 ^ ws := by wr_omega
  sep_step -- mem[pLogTbl + 0] := 0
  sep_step -- mem[pLogTbl + 1] := 0
  sep_step -- x := 2
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[n, pLogTbl, st.1, st.2.2.1, st.2.2.2],
      RefGraftLogTblInv n st.1 st.2.1,
      45 * (n - st.1) + 12,
      [Assn.list pLogTbl st.2.1]⟩ : SInv))
    (fun st => n - st.1)
    from (2, (tbl0.set 0 0).set 1 0, 0, 0)
    with ⟨x, tbl, h0, v0⟩
  · rw [RefGraftLogTblInv_def] at hinv
    rcases hinv with ⟨hx2, hx_le, htbl_len, hlog_ok⟩
    have hx_lt : x < n := by wr_omega
    have hhalf_eq : x >>> 1 = x / 2 := Nat.shiftRight_eq_div_pow x 1
    have hhalf_lt : x / 2 < x := by wr_omega
    have hhalf_n : x / 2 < n := by wr_omega
    have hp_h : pLogTbl + (x >>> 1) < 2 ^ ws := by rw [hhalf_eq]; wr_omega
    have hp_x : pLogTbl + x < 2 ^ ws := by wr_omega
    have hv_val : tbl[x / 2]'(by wr_omega) = Nat.log 2 (x / 2) := by
      have h1 := hlog_ok (x / 2) hhalf_lt
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h1
    have hlog_step : Nat.log 2 (x / 2) + 1 = Nat.log 2 x := by
      rw [Nat.log_of_one_lt_of_le (by decide) hx2]
    have hlog_lt : Nat.log 2 x < n := by
      have h1 : Nat.log 2 x < x := Nat.log_lt_self 2 (by wr_omega)
      wr_omega
    sep_step -- half := x >>> 1
    sep_step -- v := mem[pLogTbl + half]
    have hv1 : v = Nat.log 2 (x / 2) := by
      rw [hv, ← hv_val]
      rw [← List.getD_eq_getElem tbl 0 (by wr_omega), ← List.getD_eq_getElem tbl 0 (by wr_omega), hhalf_eq]
    subst hv1
    sep_step -- mem[pLogTbl + x] := v + 1
    have hinv' : RefGraftLogTblInv n (x + 1) (tbl.set x (Nat.log 2 (x / 2) + 1)) := by
      rw [RefGraftLogTblInv_def]
      refine ⟨by wr_omega, by wr_omega, by simp [htbl_len], fun j hj => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [htbl_len]; wr_omega), List.getElem_set]
      by_cases hjx : j = x
      · subst hjx; simp only [↓reduceIte, hlog_step]
      · simp only [Ne.symm hjx, ↓reduceIte]
        have hprev := hlog_ok j (by wr_omega)
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hprev
    sep_step -- x := x + 1
  · rw [RefGraftLogTblInv_def] at hinv
    rcases hinv with ⟨hx2, hx_le, htbl_len, hlog_ok⟩
    have hx_eq : x = n := by wr_omega
    subst x
    have htbl_eq : tbl = refGraftLogTblList n := by
      apply List.ext_getElem
      · rw [htbl_len, refGraftLogTblList_length]
      · intro j hj1 hj2
        have h1 := hlog_ok j (by wr_omega)
        rw [List.getD_eq_getElem _ _ hj1] at h1
        rw [h1]; simp [refGraftLogTblList]
    subst htbl_eq
    sep_step -- return 0
  · rw [RefGraftLogTblInv_def]
    refine ⟨le_rfl, hn2, by simp [hlen], fun j hj => ?_⟩
    have hj01 : j = 0 ∨ j = 1 := by wr_omega
    rcases hj01 with rfl | rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega)]; simp
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega)]; simp

/-! ### 3. `refGraftGroupByLeaf` -/

/-- Pure linked-list traversal following `leafNext` for `k` steps starting at `cur`. -/
def refGraftWalkLeaf (leafNext : List ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | cur, k + 1 => cur :: refGraftWalkLeaf leafNext (leafNext.getD cur 0) k

lemma refGraftWalkLeaf_length (leafNext : List ℕ) (cur k : ℕ) :
    (refGraftWalkLeaf leafNext cur k).length = k := by
  induction k generalizing cur with
  | zero => rfl
  | succ k ih => simp [refGraftWalkLeaf, ih]

lemma refGraftWalkLeaf_set_of_not_mem (leafNext : List ℕ) (idx val cur k : ℕ)
    (hnot : idx ∉ refGraftWalkLeaf leafNext cur k) :
    refGraftWalkLeaf (leafNext.set idx val) cur k = refGraftWalkLeaf leafNext cur k := by
  induction k generalizing cur with
  | zero => rfl
  | succ k ih =>
    dsimp only [refGraftWalkLeaf] at hnot ⊢
    have hne : cur ≠ idx := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : idx ∉ refGraftWalkLeaf leafNext (leafNext.getD cur 0) k :=
      fun h => hnot (List.mem_cons_of_mem _ h)
    have hget : (leafNext.set idx val).getD cur 0 = leafNext.getD cur 0 := by
      by_cases hc : cur < leafNext.length
      · rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getD_eq_getElem _ _ hc,
          List.getElem_set_ne (Ne.symm hne)]
      · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]
    rw [hget, ih _ hnot']

/-- Pure list of component indices assigned to leaf `ell` (in descending order, matching push-front). -/
def refGraftLeafComps (targetLeaf : List ℕ) (numComps ell : ℕ) : List ℕ :=
  ((List.range numComps).filter fun cid => targetLeaf.getD cid 0 == ell).reverse

lemma refGraftLeafComps_succ (targetLeaf : List ℕ) (k ell : ℕ) :
    refGraftLeafComps targetLeaf (k + 1) ell =
      if targetLeaf.getD k 0 = ell then k :: refGraftLeafComps targetLeaf k ell
      else refGraftLeafComps targetLeaf k ell := by
  unfold refGraftLeafComps
  rw [List.range_succ, List.filter_append, List.reverse_append]
  by_cases h : targetLeaf.getD k 0 = ell
  · have hb : (targetLeaf.getD k 0 == ell) = true := beq_iff_eq.mpr h
    rw [List.filter_cons, hb, List.filter_nil]
    simp only [↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, h]
  · have hb : (targetLeaf.getD k 0 == ell) = false := beq_false_of_ne h
    rw [List.filter_cons, hb, List.filter_nil]
    simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append, h]

lemma refGraftLeafComps_lt {targetLeaf : List ℕ} {k ell x : ℕ}
    (hx : x ∈ refGraftLeafComps targetLeaf k ell) : x < k := by
  unfold refGraftLeafComps at hx
  rw [List.mem_reverse, List.mem_filter, List.mem_range] at hx
  exact hx.1

lemma refGraftLeafComps_nodup (targetLeaf : List ℕ) (numComps ell : ℕ) :
    (refGraftLeafComps targetLeaf numComps ell).Nodup := by
  unfold refGraftLeafComps
  exact List.nodup_reverse.mpr (List.Nodup.filter _ List.nodup_range)

lemma refGraftLeafComps_mem_iff (targetLeaf : List ℕ) (numComps ell cid : ℕ) :
    cid ∈ refGraftLeafComps targetLeaf numComps ell ↔
      cid < numComps ∧ targetLeaf.getD cid 0 = ell := by
  unfold refGraftLeafComps
  simp [List.mem_reverse, List.mem_filter, List.mem_range]

/-- Pure model of `refGraftGroupByLeaf` after `k` steps. -/
def refGraftGroupByLeafModel (targetLeaf : List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ → List ℕ × List ℕ × List ℕ
  | 0, st => st
  | k + 1, st =>
    let (head, next, cnt) := refGraftGroupByLeafModel targetLeaf k st
    let ell := targetLeaf.getD k 0
    let oldH := head.getD ell 0
    let oldC := cnt.getD ell 0
    (head.set ell k, next.set k oldH, cnt.set ell (oldC + 1))

lemma refGraftGroupByLeafModel_lengths (targetLeaf : List ℕ) (k : ℕ)
    (head0 next0 cnt0 : List ℕ) :
    let st := refGraftGroupByLeafModel targetLeaf k (head0, next0, cnt0)
    st.1.length = head0.length ∧ st.2.1.length = next0.length ∧ st.2.2.length = cnt0.length := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only [refGraftGroupByLeafModel]
    simp [ih.1, ih.2.1, ih.2.2]

/-- Correctness of `refGraftGroupByLeafModel`: for every `ell < mX`, `cnt[ell]` equals the
number of components targeting `ell`, and walking `leafNext` from `head[ell]` for `cnt[ell]`
steps yields `refGraftLeafComps targetLeaf k ell`. -/
lemma refGraftGroupByLeafModel_spec {numComps mX : ℕ} {targetLeaf head0 next0 cnt0 : List ℕ}
    (hheadL : head0.length = mX) (hnextL : next0.length = numComps) (hcntL : cnt0.length = mX)
    (hcnt0 : ∀ ell < mX, cnt0.getD ell 0 = 0)
    (htgt : ∀ cid < numComps, targetLeaf.getD cid 0 < mX) :
    ∀ k ≤ numComps,
      let st := refGraftGroupByLeafModel targetLeaf k (head0, next0, cnt0)
      ∀ ell < mX,
        st.2.2.getD ell 0 = (refGraftLeafComps targetLeaf k ell).length ∧
        refGraftWalkLeaf st.2.1 (st.1.getD ell 0) (st.2.2.getD ell 0) =
          refGraftLeafComps targetLeaf k ell := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftGroupByLeafModel]
    intro ell hell
    rw [hcnt0 ell hell]; simp [refGraftLeafComps, refGraftWalkLeaf]
  | succ k ih =>
    have hprev := ih (by wr_omega)
    dsimp only [refGraftGroupByLeafModel] at hprev ⊢
    wr_set st := refGraftGroupByLeafModel targetLeaf k (head0, next0, cnt0)
    have hstL : st.1.length = head0.length ∧ st.2.1.length = next0.length ∧ st.2.2.length = cnt0.length :=
      refGraftGroupByLeafModel_lengths targetLeaf k head0 next0 cnt0
    wr_set ellK := targetLeaf.getD k 0
    have hellK : ellK < mX := htgt k (by wr_omega)
    intro ell hell
    rw [refGraftLeafComps_succ]
    by_cases heq : ellK = ell
    · subst heq
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      have hcnt_get : (st.2.2.set ellK (st.2.2.getD ellK 0 + 1)).getD ellK 0 =
          st.2.2.getD ellK 0 + 1 := by
        rw [List.getD_eq_getElem _ _ (by simp [hstL.2.2, hcntL, hellK]), List.getElem_set_self]
      have hhead_get : (st.1.set ellK k).getD ellK 0 = k := by
        rw [List.getD_eq_getElem _ _ (by simp [hstL.1, hheadL, hellK]), List.getElem_set_self]
      have hnext_k : (st.2.1.set k (st.1.getD ellK 0)).getD k 0 = st.1.getD ellK 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hstL.2.1, hnextL]; wr_omega), List.getElem_set_self]
      have ⟨hC, hW⟩ := hprev ellK hellK
      have hnot : k ∉ refGraftWalkLeaf st.2.1 (st.1.getD ellK 0) (st.2.2.getD ellK 0) := by
        rw [hW]; intro hm; exact absurd (refGraftLeafComps_lt hm) (lt_irrefl _)
      refine ⟨by rw [hcnt_get, hC]; simp, ?_⟩
      rw [hcnt_get, hhead_get]
      dsimp only [refGraftWalkLeaf]
      rw [hnext_k, refGraftWalkLeaf_set_of_not_mem _ _ _ _ _ hnot, hW]
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      have hcnt_get : (st.2.2.set ellK (st.2.2.getD ellK 0 + 1)).getD ell 0 =
          st.2.2.getD ell 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hstL.2.2, hcntL, hell]),
          List.getElem_set_ne heq, ← List.getD_eq_getElem st.2.2 0 (by rw [hstL.2.2, hcntL]; exact hell)]
      have hhead_get : (st.1.set ellK k).getD ell 0 = st.1.getD ell 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hstL.1, hheadL, hell]),
          List.getElem_set_ne heq, ← List.getD_eq_getElem st.1 0 (by rw [hstL.1, hheadL]; exact hell)]
      have ⟨hC, hW⟩ := hprev ell hell
      have hnot : k ∉ refGraftWalkLeaf st.2.1 (st.1.getD ell 0) (st.2.2.getD ell 0) := by
        rw [hW]; intro hm; exact absurd (refGraftLeafComps_lt hm) (lt_irrefl _)
      refine ⟨by rw [hcnt_get, hC], ?_⟩
      rw [hcnt_get, hhead_get, refGraftWalkLeaf_set_of_not_mem _ _ _ _ _ hnot, hW]

/-- Links each component `cid < numComps` into the singly-linked list of its target leaf
`targetLeaf[cid]` in `O(numComps + 1)` time. -/
wram_def refGraftGroupByLeaf (numComps, pTargetLeaf, pLeafHead, pLeafNext, pLeafCount) {
  cid := 0
  while cid < numComps {
    ell := mem[pTargetLeaf + cid]
    oldH := mem[pLeafHead + ell]
    mem[pLeafNext + cid] := oldH
    mem[pLeafHead + ell] := cid
    cnt := mem[pLeafCount + ell]
    mem[pLeafCount + ell] := cnt + 1
    cid := cid + 1
  }
  return 0
}

structure RefGraftGroupLeafIn where
  numComps : ℕ
  mX : ℕ
  targetLeaf : List ℕ
  leafHead0 : List ℕ
  leafNext0 : List ℕ
  leafCount0 : List ℕ

def refGraftGroupByLeafSpec (ws : ℕ) : Spec RefGraftGroupLeafIn where
  pre := fun d args =>
    ⨆ (pTargetLeaf : ℕ) (pLeafHead : ℕ) (pLeafNext : ℕ) (pLeafCount : ℕ),
      ⌜args = [d.numComps, pTargetLeaf, pLeafHead, pLeafNext, pLeafCount] ∧
        d.targetLeaf.length = d.numComps ∧
        d.leafHead0.length = d.mX ∧
        d.leafNext0.length = d.numComps ∧
        d.leafCount0.length = d.mX ∧
        (∀ cid < d.numComps, d.targetLeaf.getD cid 0 < d.mX) ∧
        (∀ ell < d.mX, d.leafCount0.getD ell 0 = 0) ∧
        d.numComps + d.mX + 32 < 2 ^ ws⌝ *
      Assn.list pTargetLeaf d.targetLeaf *
      Assn.list pLeafHead d.leafHead0 *
      Assn.list pLeafNext d.leafNext0 *
      Assn.list pLeafCount d.leafCount0
  post := fun d args o =>
    ⨆ (pTargetLeaf : ℕ) (pLeafHead : ℕ) (pLeafNext : ℕ) (pLeafCount : ℕ),
      let res := refGraftGroupByLeafModel d.targetLeaf d.numComps
        (d.leafHead0, d.leafNext0, d.leafCount0)
      ⌜args = [d.numComps, pTargetLeaf, pLeafHead, pLeafNext, pLeafCount] ∧ o = 0⌝ *
      Assn.list pTargetLeaf d.targetLeaf *
      Assn.list pLeafHead res.1 *
      Assn.list pLeafNext res.2.1 *
      Assn.list pLeafCount res.2.2

private irreducible_def RefGraftGroupLeafInv (d : RefGraftGroupLeafIn)
    (cid : ℕ) (headCur nextCur cntCur : List ℕ) : Prop :=
  cid ≤ d.numComps ∧
  let st := refGraftGroupByLeafModel d.targetLeaf cid (d.leafHead0, d.leafNext0, d.leafCount0)
  headCur = st.1 ∧ nextCur = st.2.1 ∧ cntCur = st.2.2

set_option maxHeartbeats 600000 in
theorem refGraftGroupByLeaf_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftGroupByLeaf) :
    Meets ws prog f ((refGraftGroupByLeafSpec ws).withCost fun d _ => 70 * d.numComps + 30) := by
  sep_enter d with htL hhL hnL hcL htgt hcnt0 hws
  sep_words
  have hpT_end : 0 < d.targetLeaf.length → pTargetLeaf + d.targetLeaf.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpH_end : 0 < d.leafHead0.length → pLeafHead + d.leafHead0.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpN_end : 0 < d.leafNext0.length → pLeafNext + d.leafNext0.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpC_end : 0 < d.leafCount0.length → pLeafCount + d.leafCount0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  sep_step -- cid := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.numComps, pTargetLeaf, pLeafHead, pLeafNext, pLeafCount,
       st.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      RefGraftGroupLeafInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      70 * (d.numComps - st.1) + 12,
      [Assn.list pTargetLeaf d.targetLeaf, Assn.list pLeafHead st.2.1,
       Assn.list pLeafNext st.2.2.1, Assn.list pLeafCount st.2.2.2.1]⟩ : SInv))
    (fun st => d.numComps - st.1)
    from (0, d.leafHead0, d.leafNext0, d.leafCount0, 0, 0, 0)
    with ⟨cid, headCur, nextCur, cntCur, e0, oh0, c0⟩
  · rw [RefGraftGroupLeafInv_def] at hinv
    rcases hinv with ⟨hcid_le, hh_eq, hn_eq, hc_eq⟩
    have hcid_lt : cid < d.numComps := by wr_omega
    have hlens := refGraftGroupByLeafModel_lengths d.targetLeaf cid d.leafHead0 d.leafNext0 d.leafCount0
    have hh_len : headCur.length = d.mX := by rw [hh_eq, hlens.1, hhL]
    have hn_len : nextCur.length = d.numComps := by rw [hn_eq, hlens.2.1, hnL]
    have hc_len : cntCur.length = d.mX := by rw [hc_eq, hlens.2.2, hcL]
    wr_set ellVal := d.targetLeaf[cid]'(by wr_omega)
    have hell_get : d.targetLeaf.getD cid 0 = ellVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hell_lt : ellVal < d.mX := by rw [← hell_get]; exact htgt cid hcid_lt
    have hcnt_spec := (refGraftGroupByLeafModel_spec hhL hnL hcL hcnt0 htgt cid hcid_le ellVal hell_lt).1
    have hcnt_le : cntCur[ellVal]'(by wr_omega) ≤ cid := by
      have h1 : (refGraftLeafComps d.targetLeaf cid ellVal).length ≤ cid := by
        unfold refGraftLeafComps
        rw [List.length_reverse]
        exact le_trans (List.length_filter_le ..) (by simp)
      rw [← hc_eq, List.getD_eq_getElem _ _ (by wr_omega)] at hcnt_spec
      wr_omega
    have hpT_c : pTargetLeaf + cid < 2 ^ ws := by have := hpT_end (by wr_omega); wr_omega
    have hpH_e : pLeafHead + ellVal < 2 ^ ws := by have := hpH_end (by wr_omega); wr_omega
    have hpN_c : pLeafNext + cid < 2 ^ ws := by have := hpN_end (by wr_omega); wr_omega
    have hpC_e : pLeafCount + ellVal < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- ell := mem[pTargetLeaf + cid]
    have hell_eq : ell = ellVal := hell; subst hell_eq
    sep_step -- oldH := mem[pLeafHead + ell]
    sep_step -- mem[pLeafNext + cid] := oldH
    sep_step -- mem[pLeafHead + ell] := cid
    sep_step -- cnt := mem[pLeafCount + ell]
    sep_step -- mem[pLeafCount + ell] := cnt + 1
    have hinv' : RefGraftGroupLeafInv d (cid + 1)
        (headCur.set ellVal cid)
        (nextCur.set cid (headCur[ellVal]'(by wr_omega)))
        (cntCur.set ellVal (cntCur[ellVal]'(by wr_omega) + 1)) := by
      rw [RefGraftGroupLeafInv_def]; dsimp only [refGraftGroupByLeafModel]
      rw [← hh_eq, ← hn_eq, ← hc_eq, hell_get,
        List.getD_eq_getElem headCur 0 (by wr_omega),
        List.getD_eq_getElem cntCur 0 (by wr_omega)]
      exact ⟨by wr_omega, rfl, rfl, rfl⟩
    sep_step -- cid := cid + 1
  · rw [RefGraftGroupLeafInv_def] at hinv
    rcases hinv with ⟨hcid_le, hh_eq, hn_eq, hc_eq⟩
    have hcid_eq : cid = d.numComps := by wr_omega
    subst hcid_eq; subst hh_eq; subst hn_eq; subst hc_eq
    sep_step -- return 0
  · rw [RefGraftGroupLeafInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

/-! ### 4. `refGraftFillBags` -/

/-- Pure model of `refGraftFillBags` after `k` steps (`k ≤ nInt`). -/
def refGraftFillBagsModel (bl base B : ℕ) (srcRow : List ℕ) :
    ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | 0, st => st
  | k + 1, st =>
    let (locBL, dstBag) := refGraftFillBagsModel bl base B srcRow k st
    let rowNew := srcRow.take bl ++ (flatRow dstBag B k).drop bl
    (locBL.set (base + k) bl,
     dstBag.take (k * B) ++ rowNew ++ dstBag.drop ((k + 1) * B))

lemma refGraftFillBagsModel_lengths (bl base nInt B : ℕ) (srcRow locBL0 dstBag0 : List ℕ)
    (hbl : bl ≤ B) (hsrcL : srcRow.length = B) (hdstL : dstBag0.length = nInt * B) :
    ∀ k ≤ nInt,
      let st := refGraftFillBagsModel bl base B srcRow k (locBL0, dstBag0)
      st.1.length = locBL0.length ∧ st.2.length = nInt * B := by
  intro k hk
  induction k with
  | zero => exact ⟨rfl, hdstL⟩
  | succ k ih =>
    have hprev := ih (by wr_omega)
    dsimp only [refGraftFillBagsModel]
    refine ⟨by simp [hprev.1], ?_⟩
    have hfr := flatRow_length hprev.2 (show k < nInt by wr_omega)
    have h1 : (k + 1) * B ≤ nInt * B := Nat.mul_le_mul_right B hk
    have h2 : k * B + B = (k + 1) * B := by ring
    simp only [List.length_append, List.length_take, List.length_drop, hsrcL, hfr, hprev.2]
    wr_omega

lemma refGraftFillBagsModel_bl_length (bl base B : ℕ) (srcRow locBL0 dstBag0 : List ℕ) (k : ℕ) :
    (refGraftFillBagsModel bl base B srcRow k (locBL0, dstBag0)).1.length = locBL0.length := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [refGraftFillBagsModel]; rw [List.length_set, ih]

lemma refGraftFillBagsModel_get_bl {bl base nInt B : ℕ} {srcRow locBL0 dstBag0 : List ℕ}
    (_hbase : base + nInt ≤ locBL0.length) :
    ∀ k ≤ nInt, ∀ u < locBL0.length,
      (refGraftFillBagsModel bl base B srcRow k (locBL0, dstBag0)).1.getD u 0 =
        if base ≤ u ∧ u < base + k then bl else locBL0.getD u 0 := by
  intro k hk
  induction k with
  | zero => intro u _; simp [refGraftFillBagsModel]
  | succ k ih =>
    have hprev := ih (by wr_omega)
    intro u hu
    dsimp only [refGraftFillBagsModel]
    have hlen := refGraftFillBagsModel_bl_length bl base B srcRow locBL0 dstBag0 k
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hu), List.getElem_set]
    by_cases heq : base + k = u
    · subst heq; simp only [↓reduceIte]
      rw [ite_eq_left_iff.mpr fun h => absurd (by wr_omega) h]
    · simp only [heq, ↓reduceIte]
      rw [← List.getD_eq_getElem _ _ (by rw [hlen]; exact hu), hprev u hu]
      by_cases h1 : base ≤ u ∧ u < base + k
      · rw [ite_eq_left_iff.mpr fun h => absurd h1 h,
          ite_eq_left_iff.mpr fun h => absurd (by wr_omega) h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1,
          ite_eq_right_iff.mpr fun h => absurd (by wr_omega) h1]

lemma refGraftFillBagsModel_flatRow_take {bl base nInt B : ℕ} {srcRow locBL0 dstBag0 : List ℕ}
    (hbl : bl ≤ B) (hsrcL : srcRow.length = B) (hdstL : dstBag0.length = nInt * B) :
    ∀ k ≤ nInt, ∀ i < k,
      (flatRow (refGraftFillBagsModel bl base B srcRow k (locBL0, dstBag0)).2 B i).take bl =
        srcRow.take bl := by
  intro k hk
  induction k with
  | zero => intro i hi; wr_omega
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
      simp only [rowNew, List.take_append_of_le_length (show bl ≤ (srcRow.take bl).length by
        rw [List.length_take, hsrcL]; wr_omega), List.take_take, Nat.min_self]
    · have hi_lt : i < k := by wr_omega
      have hflat_i : flatRow (bag.take (k * B) ++ rowNew ++ bag.drop ((k + 1) * B)) B i =
          flatRow bag B i := by
        unfold flatRow
        have hiB_le : (i + 1) * B ≤ k * B := Nat.mul_le_mul_right B hi_lt
        have hiB_eq : i * B + B = (i + 1) * B := by ring
        rw [List.append_assoc, List.drop_append]
        have h1 : (bag.take (k * B)).drop (i * B) = (bag.drop (i * B)).take ((k - i) * B) := by
          rw [List.drop_take]; congr 1; rw [Nat.sub_mul]
        rw [htkL, show i * B - k * B = 0 by wr_omega, List.drop_zero]
        rw [List.take_append_of_le_length (by
          rw [List.length_drop, htkL]; wr_omega)]
        rw [h1, List.take_take, Nat.min_eq_left (by
          have : 1 ≤ k - i := by wr_omega
          have := Nat.mul_le_mul_right B this; wr_omega)]
      rw [hflat_i]; exact hprev i hi_lt

/-- Copies `bl` and `srcRow[0..bl)` into `nInt` fresh internal nodes `base .. base + nInt - 1`
in `O(nInt * (bl + 1) + 1)` time. -/
wram_def refGraftFillBags (copyRowP : ℕ) (bl, base, nInt, B, pSrcRow, pLocBL, pLocBagDst) {
  i := 0
  while i < nInt {
    mem[pLocBL + (base + i)] := bl
    off := i * B
    _u := copyRowP(pSrcRow, pLocBagDst + off, bl)
    i := i + 1
  }
  return 0
}

structure RefGraftFillBagsIn where
  bl : ℕ
  base : ℕ
  nInt : ℕ
  B : ℕ
  srcRow : List ℕ
  locBL : List ℕ
  dstBag : List ℕ

def refGraftFillBagsSpec (ws : ℕ) : Spec RefGraftFillBagsIn where
  pre := fun d args =>
    ⨆ (pSrcRow : ℕ) (pLocBL : ℕ) (pLocBagDst : ℕ),
      ⌜args = [d.bl, d.base, d.nInt, d.B, pSrcRow, pLocBL, pLocBagDst] ∧
        d.bl ≤ d.B ∧
        d.srcRow.length = d.B ∧
        d.base + d.nInt ≤ d.locBL.length ∧
        d.dstBag.length = d.nInt * d.B ∧
        d.nInt * d.B + d.locBL.length + d.B + 32 < 2 ^ ws⌝ *
      Assn.list pSrcRow d.srcRow *
      Assn.list pLocBL d.locBL *
      Assn.list pLocBagDst d.dstBag
  post := fun d args o =>
    ⨆ (pSrcRow : ℕ) (pLocBL : ℕ) (pLocBagDst : ℕ),
      let res := refGraftFillBagsModel d.bl d.base d.B d.srcRow d.nInt (d.locBL, d.dstBag)
      ⌜args = [d.bl, d.base, d.nInt, d.B, pSrcRow, pLocBL, pLocBagDst] ∧ o = 0⌝ *
      Assn.list pSrcRow d.srcRow *
      Assn.list pLocBL res.1 *
      Assn.list pLocBagDst res.2

private irreducible_def RefGraftFillBagsInv (d : RefGraftFillBagsIn)
    (i : ℕ) (blCur dstCur : List ℕ) : Prop :=
  i ≤ d.nInt ∧
  let st := refGraftFillBagsModel d.bl d.base d.B d.srcRow i (d.locBL, d.dstBag)
  blCur = st.1 ∧ dstCur = st.2

set_option maxHeartbeats 600000 in
theorem refGraftFillBags_meets {ws : ℕ} {prog : Program} {f copyRowP : ℕ}
    (hp : prog.procs[f]? = some (refGraftFillBags copyRowP))
    (hcopy : Meets ws prog copyRowP ((refGraftCopyRowSpec ws).withCost fun (len, _, _) _ => 35 * len + 25)) :
    Meets ws prog f ((refGraftFillBagsSpec ws).withCost fun d _ =>
      d.nInt * (35 * d.bl + 65) + 30) := by
  sep_enter d with hbl hsrcL hbase hdstL hws
  sep_words
  have hpBL_end : 0 < d.locBL.length → pLocBL + d.locBL.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpDst_end : 0 < d.dstBag.length → pLocBagDst + d.dstBag.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[d.bl, d.base, d.nInt, d.B, pSrcRow, pLocBL, pLocBagDst, st.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftFillBagsInv d st.1 st.2.1 st.2.2.1,
      (d.nInt - st.1) * (35 * d.bl + 65) + 12,
      [Assn.list pSrcRow d.srcRow, Assn.list pLocBL st.2.1, Assn.list pLocBagDst st.2.2.1]⟩ : SInv))
    (fun st => d.nInt - st.1)
    from (0, d.locBL, d.dstBag, 0, 0)
    with ⟨i, blCur, dstCur, off0, u0⟩
  · rw [RefGraftFillBagsInv_def] at hinv
    rcases hinv with ⟨hi_le, hbl_eq, hdst_eq⟩
    have hi_lt : i < d.nInt := by wr_omega
    have hlens := refGraftFillBagsModel_lengths d.bl d.base d.nInt d.B d.srcRow d.locBL d.dstBag
      hbl hsrcL hdstL i hi_le
    have hbl_len : blCur.length = d.locBL.length := by rw [hbl_eq, hlens.1]
    have hdst_len : dstCur.length = d.nInt * d.B := by rw [hdst_eq, hlens.2]
    have hpBL_i : pLocBL + (d.base + i) < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hoff_le : i * d.B ≤ d.nInt * d.B := Nat.mul_le_mul_right d.B (le_of_lt hi_lt)
    have hoff_ws : i * d.B < 2 ^ ws := by wr_omega
    have hpDst_i : pLocBagDst + i * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rw [hB0]; simp; assumption
      · have := hpDst_end (by rw [hdstL]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have h1 : (i + 1) * d.B ≤ d.nInt * d.B := Nat.mul_le_mul_right d.B hi_lt
        have h2 : i * d.B + d.B = (i + 1) * d.B := by ring
        wr_omega
    have hrow_len : (flatRow dstCur d.B i).length = d.B := flatRow_length hdst_len hi_lt
    sep_step -- mem[pLocBL + (base + i)] := bl
    sep_step -- off := i * B
    have ho1 : off = i * d.B := hoff; subst ho1
    sep_apply (assn_flat_split_row pLocBagDst hdst_len hi_lt)
    sep_step from ((d.bl, d.srcRow, flatRow dstCur d.B i))
    have hrowNew_len : (d.srcRow.take d.bl ++ (flatRow dstCur d.B i).drop d.bl).length = d.B := by
      simp only [List.length_append, List.length_take, List.length_drop, hsrcL, hrow_len]; wr_omega
    sep_apply (assn_flat_set_row pLocBagDst hdst_len hrowNew_len hi_lt).symm
    have hinv' : RefGraftFillBagsInv d (i + 1) (blCur.set (d.base + i) d.bl)
        (dstCur.take (i * d.B) ++ (d.srcRow.take d.bl ++ (flatRow dstCur d.B i).drop d.bl) ++
          dstCur.drop ((i + 1) * d.B)) := by
      rw [RefGraftFillBagsInv_def]; dsimp only [refGraftFillBagsModel]
      rw [← hbl_eq, ← hdst_eq]
      exact ⟨by wr_omega, rfl, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftFillBagsInv_def] at hinv
    rcases hinv with ⟨hi_le, hbl_eq, hdst_eq⟩
    have hi_eq : i = d.nInt := by wr_omega
    subst hi_eq; subst hbl_eq; subst hdst_eq
    sep_step -- return 0
  · rw [RefGraftFillBagsInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

/-! ### 5. Summing the weights of a leaf (`refGraftSumWalkModel`) -/

/-- Pure prefix sum of `unitWeight` along the first `i` nodes of `refGraftWalkLeaf`. -/
def refGraftSumWalkModel (leafNext unitWeight : List ℕ) (head : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, head)
  | i + 1 =>
    let (acc, cur) := refGraftSumWalkModel leafNext unitWeight head i
    (acc + unitWeight.getD cur 0, leafNext.getD cur 0)

lemma refGraftSumWalkModel_shift (leafNext unitWeight : List ℕ) (m cur : ℕ) :
    refGraftSumWalkModel leafNext unitWeight cur (m + 1) =
      (unitWeight.getD cur 0 + (refGraftSumWalkModel leafNext unitWeight (leafNext.getD cur 0) m).1,
       (refGraftSumWalkModel leafNext unitWeight (leafNext.getD cur 0) m).2) := by
  induction m with
  | zero => simp [refGraftSumWalkModel]
  | succ m ih =>
    have h1 : refGraftSumWalkModel leafNext unitWeight cur (m + 2) =
        let p := refGraftSumWalkModel leafNext unitWeight cur (m + 1)
        (p.1 + unitWeight.getD p.2 0, leafNext.getD p.2 0) := rfl
    rw [h1, ih]
    dsimp only [refGraftSumWalkModel]
    simp [Nat.add_assoc]

lemma refGraftSumWalkModel_snd_shift (leafNext unitWeight : List ℕ) (m cur : ℕ) :
    (refGraftSumWalkModel leafNext unitWeight cur (m + 1)).2 =
      (refGraftSumWalkModel leafNext unitWeight (leafNext.getD cur 0) m).2 := by
  rw [refGraftSumWalkModel_shift]

lemma refGraftWalkLeaf_succ_right (leafNext unitWeight : List ℕ) (head m : ℕ) :
    refGraftWalkLeaf leafNext head (m + 1) =
      refGraftWalkLeaf leafNext head m ++ [(refGraftSumWalkModel leafNext unitWeight head m).2] := by
  induction m generalizing head with
  | zero => simp [refGraftWalkLeaf, refGraftSumWalkModel]
  | succ m ih =>
    rw [refGraftSumWalkModel_snd_shift]
    change head :: refGraftWalkLeaf leafNext (leafNext.getD head 0) (m + 1) =
      (head :: refGraftWalkLeaf leafNext (leafNext.getD head 0) m) ++
        [(refGraftSumWalkModel leafNext unitWeight (leafNext.getD head 0) m).2]
    rw [ih (leafNext.getD head 0)]; rfl

lemma refGraftWalkLeaf_prefix (leafNext : List ℕ) (head : ℕ) :
    ∀ {m k : ℕ}, m ≤ k → ∃ suf, refGraftWalkLeaf leafNext head k =
      refGraftWalkLeaf leafNext head m ++ suf := by
  intro m k hm
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by wr_omega
    subst m; exact ⟨[], by simp⟩
  | succ k' ih =>
    by_cases hmk : m = k' + 1
    · subst hmk; exact ⟨[], by simp⟩
    · obtain ⟨suf, hsuf⟩ := ih (m := m) (by wr_omega)
      refine ⟨suf ++ [(refGraftSumWalkModel leafNext [] head k').2], ?_⟩
      rw [refGraftWalkLeaf_succ_right leafNext [] head k', hsuf, List.append_assoc]

lemma refGraftSumWalkModel_cur_eq (leafNext unitWeight : List ℕ) (head k : ℕ) :
    ∀ i < k, (refGraftSumWalkModel leafNext unitWeight head i).2 =
      (refGraftWalkLeaf leafNext head k).getD i 0 := by
  intro i hi
  induction i generalizing head k with
  | zero =>
    cases k with
    | zero => wr_omega
    | succ k => simp [refGraftSumWalkModel, refGraftWalkLeaf]
  | succ i ih =>
    cases k with
    | zero => wr_omega
    | succ k =>
      rw [refGraftSumWalkModel_snd_shift]
      dsimp only [refGraftWalkLeaf]
      exact ih (leafNext.getD head 0) k (by wr_omega)

/-! ### 6. Capped buckets (`refGraftBucketCountModel`, `refGraftBucketPrefix`) -/

/-- Pure bucket-counting model along `refGraftWalkLeaf`. -/
def refGraftBucketCountModel (k Q : ℕ) (leafNext unitWeight : List ℕ) (head : ℕ)
    (bCount0 : List ℕ) : ℕ → ℕ × List ℕ
  | 0 => (head, bCount0)
  | i + 1 =>
    let (cur, bc) := refGraftBucketCountModel k Q leafNext unitWeight head bCount0 i
    let b := refGraftCappedBucket k Q (unitWeight.getD cur 0)
    (leafNext.getD cur 0, bc.set b (bc.getD b 0 + 1))

lemma refGraftBucketCountModel_length (k Q : ℕ) (leafNext unitWeight : List ℕ) (head : ℕ)
    (bCount0 : List ℕ) (i : ℕ) :
    (refGraftBucketCountModel k Q leafNext unitWeight head bCount0 i).2.length = bCount0.length := by
  induction i with
  | zero => rfl
  | succ i ih => dsimp only [refGraftBucketCountModel]; rw [List.length_set, ih]

lemma refGraftBucketCountModel_cur (k Q : ℕ) (leafNext unitWeight : List ℕ) (head : ℕ)
    (bCount0 : List ℕ) (i : ℕ) :
    (refGraftBucketCountModel k Q leafNext unitWeight head bCount0 i).1 =
      (refGraftSumWalkModel leafNext unitWeight head i).2 := by
  induction i with
  | zero => rfl
  | succ i ih => dsimp only [refGraftBucketCountModel, refGraftSumWalkModel]; rw [ih]

lemma refGraftBucketCountModel_spec (k Q : ℕ) (leafNext unitWeight bCount0 : List ℕ) (head : ℕ)
    (hbcL : LTree.ceilLog2 k + 1 ≤ bCount0.length)
    (hbc0 : ∀ b ≤ LTree.ceilLog2 k, bCount0.getD b 0 = 0) :
    ∀ i ≤ k, ∀ b ≤ LTree.ceilLog2 k,
      (refGraftBucketCountModel k Q leafNext unitWeight head bCount0 i).2.getD b 0 =
        ((refGraftWalkLeaf leafNext head i).filter
          fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)).length := by
  intro i hi
  induction i with
  | zero =>
    intro b hb
    dsimp only [refGraftBucketCountModel, refGraftWalkLeaf]
    rw [hbc0 b hb]; rfl
  | succ i ih =>
    intro b hb
    have hprev := ih (by wr_omega) b hb
    dsimp only [refGraftBucketCountModel]
    rw [refGraftBucketCountModel_cur]
    wr_set cur := (refGraftSumWalkModel leafNext unitWeight head i).2
    wr_set bc := (refGraftBucketCountModel k Q leafNext unitWeight head bCount0 i).2
    wr_set bCur := refGraftCappedBucket k Q (unitWeight.getD cur 0)
    have hbc_len : bc.length = bCount0.length :=
      refGraftBucketCountModel_length k Q leafNext unitWeight head bCount0 i
    have hbCur_le : bCur ≤ LTree.ceilLog2 k := refGraftCappedBucket_le k Q _
    rw [refGraftWalkLeaf_succ_right leafNext unitWeight head i, List.filter_append, List.length_append]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hbc_len]; wr_omega), List.getElem_set]
    by_cases hbeq : bCur = b
    · subst b
      have hfilt1 : [cur].filter (fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCur)) =
          [cur] := by
        rw [List.filter_cons, decide_eq_true rfl, List.filter_nil]; rfl
      rw [hfilt1, ite_eq_left_iff.mpr fun h => absurd rfl h]
      simp only [List.length_cons, List.length_nil]
      rw [hprev]
    · have hfilt0 : [cur].filter (fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)) =
          [] := by
        rw [List.filter_cons, decide_eq_false hbeq, List.filter_nil]; rfl
      rw [hfilt0, ite_eq_right_iff.mpr fun h => absurd h hbeq]
      simp only [List.length_nil, Nat.add_zero]
      rw [← List.getD_eq_getElem bc 0 (by rw [hbc_len]; wr_omega), hprev]

/-- Pure prefix-sum model for `refGraftBucketPrefix`. -/
def refGraftBucketPrefixModel (bCount : List ℕ) :
    ℕ → ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ
  | 0, st => st
  | i + 1, st =>
    let (acc, bOff, bCur) := refGraftBucketPrefixModel bCount i st
    (acc + bCount.getD i 0, bOff.set i acc, bCur.set i acc)

lemma refGraftBucketPrefixModel_lengths (bCount bOff0 bCur0 : List ℕ) (i : ℕ) :
    let st := refGraftBucketPrefixModel bCount i (0, bOff0, bCur0)
    st.2.1.length = bOff0.length ∧ st.2.2.length = bCur0.length := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih => dsimp only [refGraftBucketPrefixModel]; simp [ih.1, ih.2]

lemma refGraftBucketPrefixModel_acc (bCount bOff0 bCur0 : List ℕ) (i : ℕ) :
    (refGraftBucketPrefixModel bCount i (0, bOff0, bCur0)).1 =
      ((List.range i).map fun j => bCount.getD j 0).sum := by
  induction i with
  | zero => simp [refGraftBucketPrefixModel]
  | succ i ih =>
    dsimp only [refGraftBucketPrefixModel]
    rw [ih, List.range_succ, List.map_append, List.sum_append]
    simp

lemma refGraftBucketPrefixModel_get {bCount bOff0 bCur0 : List ℕ} {nB : ℕ}
    (hoffL : nB ≤ bOff0.length) (hcurL : nB ≤ bCur0.length) :
    ∀ i ≤ nB, ∀ j < i,
      (refGraftBucketPrefixModel bCount i (0, bOff0, bCur0)).2.1.getD j 0 =
        ((List.range j).map fun t => bCount.getD t 0).sum ∧
      (refGraftBucketPrefixModel bCount i (0, bOff0, bCur0)).2.2.getD j 0 =
        ((List.range j).map fun t => bCount.getD t 0).sum := by
  intro i hi
  induction i with
  | zero => intro j hj; wr_omega
  | succ i ih =>
    intro j hj
    dsimp only [refGraftBucketPrefixModel]
    have hL := refGraftBucketPrefixModel_lengths bCount bOff0 bCur0 i
    have hacc := refGraftBucketPrefixModel_acc bCount bOff0 bCur0 i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL.1]; wr_omega),
      List.getD_eq_getElem _ _ (by rw [List.length_set, hL.2]; wr_omega),
      List.getElem_set, List.getElem_set]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte, hacc, and_self]
    · simp only [hji, ↓reduceIte]
      rw [← List.getD_eq_getElem _ _ (by rw [hL.1]; wr_omega),
        ← List.getD_eq_getElem _ _ (by rw [hL.2]; wr_omega)]
      exact ih (by wr_omega) j (by wr_omega)

/-- Computes bucket offsets `bOff[0..nB)` and initial write cursors `bCur[0..nB)` from `bCount[0..nB)`
in `O(nB + 1)` time. Returns total sum `∑_{b < nB} bCount[b]`. -/
wram_def refGraftBucketPrefix (nB, pBCount, pBOff, pBCur) {
  acc := 0
  i := 0
  while i < nB {
    mem[pBOff + i] := acc
    mem[pBCur + i] := acc
    c := mem[pBCount + i]
    acc := acc + c
    i := i + 1
  }
  return acc
}

structure RefGraftBucketPrefixIn where
  nB : ℕ
  bCount : List ℕ
  bOff0 : List ℕ
  bCur0 : List ℕ

def refGraftBucketPrefixSpec (ws : ℕ) : Spec RefGraftBucketPrefixIn where
  pre := fun d args =>
    ⨆ (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ),
      ⌜args = [d.nB, pBCount, pBOff, pBCur] ∧
        d.nB ≤ d.bCount.length ∧ d.nB ≤ d.bOff0.length ∧ d.nB ≤ d.bCur0.length ∧
        ((List.range d.nB).map fun j => d.bCount.getD j 0).sum + d.nB + 32 < 2 ^ ws⌝ *
      Assn.list pBCount d.bCount * Assn.list pBOff d.bOff0 * Assn.list pBCur d.bCur0
  post := fun d args o =>
    ⨆ (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ),
      let res := refGraftBucketPrefixModel d.bCount d.nB (0, d.bOff0, d.bCur0)
      ⌜args = [d.nB, pBCount, pBOff, pBCur] ∧ o = res.1⌝ *
      Assn.list pBCount d.bCount * Assn.list pBOff res.2.1 * Assn.list pBCur res.2.2

private irreducible_def RefGraftBucketPrefixInv (d : RefGraftBucketPrefixIn)
    (i acc : ℕ) (bOff bCur : List ℕ) : Prop :=
  i ≤ d.nB ∧ (acc, bOff, bCur) = refGraftBucketPrefixModel d.bCount i (0, d.bOff0, d.bCur0)

lemma refGraftBucketPrefixModel_acc_mono (bCount bOff0 bCur0 : List ℕ) :
    ∀ {i j}, i ≤ j →
      (refGraftBucketPrefixModel bCount i (0, bOff0, bCur0)).1 ≤
      (refGraftBucketPrefixModel bCount j (0, bOff0, bCur0)).1 := by
  intro i j hij
  induction j with
  | zero =>
    have hi0 : i = 0 := by wr_omega
    subst i; exact le_rfl
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by wr_omega); dsimp only [refGraftBucketPrefixModel]; wr_omega

set_option maxHeartbeats 500000 in
theorem refGraftBucketPrefix_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBucketPrefix) :
    Meets ws prog f ((refGraftBucketPrefixSpec ws).withCost fun d _ => 55 * d.nB + 30) := by
  sep_enter d with hbcL hoffL hcurL hws
  sep_words
  have hpC_end : 0 < d.bCount.length → pBCount + d.bCount.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpO_end : 0 < d.bOff0.length → pBOff + d.bOff0.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpU_end : 0 < d.bCur0.length → pBCur + d.bCur0.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have htot_eq := refGraftBucketPrefixModel_acc d.bCount d.bOff0 d.bCur0 d.nB
  sep_step -- acc := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[d.nB, pBCount, pBOff, pBCur, st.1, st.2.1, st.2.2.2.2],
      RefGraftBucketPrefixInv d st.2.1 st.1 st.2.2.1 st.2.2.2.1,
      55 * (d.nB - st.2.1) + 12,
      [Assn.list pBCount d.bCount, Assn.list pBOff st.2.2.1, Assn.list pBCur st.2.2.2.1]⟩ : SInv))
    (fun st => d.nB - st.2.1)
    from (0, 0, d.bOff0, d.bCur0, 0)
    with ⟨acc, i, bOff, bCur, c0⟩
  · rw [RefGraftBucketPrefixInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_lt : i < d.nB := by wr_omega
    have hL := refGraftBucketPrefixModel_lengths d.bCount d.bOff0 d.bCur0 i
    have ho_len : bOff.length = d.bOff0.length := by
      have h1 : bOff = (refGraftBucketPrefixModel d.bCount i (0, d.bOff0, d.bCur0)).2.1 :=
        congrArg (fun p => p.2.1) hst_eq
      rw [h1, hL.1]
    have hu_len : bCur.length = d.bCur0.length := by
      have h1 : bCur = (refGraftBucketPrefixModel d.bCount i (0, d.bOff0, d.bCur0)).2.2 :=
        congrArg (fun p => p.2.2) hst_eq
      rw [h1, hL.2]
    have hnext_le : acc + d.bCount.getD i 0 ≤
        ((List.range d.nB).map fun j => d.bCount.getD j 0).sum := by
      rw [← htot_eq]
      have h1 := refGraftBucketPrefixModel_acc_mono d.bCount d.bOff0 d.bCur0 (show i + 1 ≤ d.nB by wr_omega)
      dsimp only [refGraftBucketPrefixModel] at h1
      rw [← hst_eq] at h1; exact h1
    have hc_get : d.bCount.getD i 0 = d.bCount[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hpO_i : pBOff + i < 2 ^ ws := by have := hpO_end (by wr_omega); wr_omega
    have hpU_i : pBCur + i < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
    have hpC_i : pBCount + i < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- mem[pBOff + i] := acc
    sep_step -- mem[pBCur + i] := acc
    sep_step -- c := mem[pBCount + i]
    sep_step -- acc := acc + c
    have hinv' : RefGraftBucketPrefixInv d (i + 1) (acc + d.bCount[i]'(by wr_omega))
        (bOff.set i acc) (bCur.set i acc) := by
      rw [RefGraftBucketPrefixInv_def]; dsimp only [refGraftBucketPrefixModel]
      rw [← hst_eq, hc_get]
      exact ⟨by wr_omega, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftBucketPrefixInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_eq : i = d.nB := by wr_omega
    subst hi_eq
    have h1 : acc = (refGraftBucketPrefixModel d.bCount d.nB (0, d.bOff0, d.bCur0)).1 :=
      congrArg Prod.fst hst_eq
    have h2 : bOff = (refGraftBucketPrefixModel d.bCount d.nB (0, d.bOff0, d.bCur0)).2.1 :=
      congrArg (fun p => p.2.1) hst_eq
    have h3 : bCur = (refGraftBucketPrefixModel d.bCount d.nB (0, d.bOff0, d.bCur0)).2.2 :=
      congrArg (fun p => p.2.2) hst_eq
    subst h1; subst h2; subst h3
    sep_step -- return acc
  · rw [RefGraftBucketPrefixInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Pure model of the scatter of a leaf's unit roots into their capped buckets. -/
def refGraftBucketScatterModel (k Q : ℕ) (leafNext unitWeight unitRoot : List ℕ) (head : ℕ)
    (bCur0 bItems0 : List ℕ) : ℕ → ℕ × List ℕ × List ℕ
  | 0 => (head, bCur0, bItems0)
  | i + 1 =>
    let (cur, bCur, bItems) :=
      refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bCur0 bItems0 i
    let b := refGraftCappedBucket k Q (unitWeight.getD cur 0)
    let pos := bCur.getD b 0
    let r := unitRoot.getD cur 0
    (leafNext.getD cur 0, bCur.set b (pos + 1), bItems.set pos r)

lemma refGraftBucketScatterModel_lengths (k Q : ℕ) (leafNext unitWeight unitRoot : List ℕ)
    (head : ℕ) (bCur0 bItems0 : List ℕ) (i : ℕ) :
    let st := refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bCur0 bItems0 i
    st.2.1.length = bCur0.length ∧ st.2.2.length = bItems0.length := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih => dsimp only [refGraftBucketScatterModel]; simp [ih.1, ih.2]

lemma refGraftBucketScatterModel_cur (k Q : ℕ) (leafNext unitWeight unitRoot : List ℕ)
    (head : ℕ) (bCur0 bItems0 : List ℕ) (i : ℕ) :
    (refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bCur0 bItems0 i).1 =
      (refGraftSumWalkModel leafNext unitWeight head i).2 := by
  induction i with
  | zero => rfl
  | succ i ih => dsimp only [refGraftBucketScatterModel, refGraftSumWalkModel]; rw [ih]

/-- Exact bucket-slice correctness of `refGraftBucketScatterModel`: for every bucket `b ≤ C_k`,
after `i ≤ k` steps, `bCur[b] = bOff[b] + |G_i(b)|` and the slice of `bItems` starting at
`bOff[b]` of length `|G_i(b)|` equals `(G_i(b)).map (unitRoot.getD · 0)`. -/
lemma refGraftBucketScatterModel_spec (k Q : ℕ)
    (leafNext unitWeight unitRoot bOff bCur0 bItems0 : List ℕ) (head : ℕ)
    (hcurL : LTree.ceilLog2 k + 1 ≤ bCur0.length)
    (hitemsL : k ≤ bItems0.length)
    (hbOff_eq : ∀ b ≤ LTree.ceilLog2 k, bCur0.getD b 0 = bOff.getD b 0)
    (hbOff_disj : ∀ b ≤ LTree.ceilLog2 k,
      let cntB := ((refGraftWalkLeaf leafNext head k).filter
        fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)).length
      bOff.getD b 0 + cntB ≤ k ∧
      ∀ b' ≤ LTree.ceilLog2 k, b < b' → bOff.getD b 0 + cntB ≤ bOff.getD b' 0) :
    ∀ i ≤ k,
      let st := refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bCur0 bItems0 i
      ∀ b ≤ LTree.ceilLog2 k,
        let Gi := (refGraftWalkLeaf leafNext head i).filter
          fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)
        st.2.1.getD b 0 = bOff.getD b 0 + Gi.length ∧
        (st.2.2.drop (bOff.getD b 0)).take Gi.length = Gi.map (fun cid => unitRoot.getD cid 0) := by
  intro i hi
  induction i with
  | zero =>
    dsimp only [refGraftBucketScatterModel, refGraftWalkLeaf]
    intro b hb
    rw [hbOff_eq b hb]; simp
  | succ i ih =>
    have hprev := ih (by wr_omega)
    dsimp only at hprev ⊢
    dsimp only [refGraftBucketScatterModel]
    rw [refGraftBucketScatterModel_cur]
    wr_set cur := (refGraftSumWalkModel leafNext unitWeight head i).2
    wr_set bCur := (refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bCur0 bItems0 i).2.1
    wr_set bItems := (refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bCur0 bItems0 i).2.2
    wr_set bCurI := refGraftCappedBucket k Q (unitWeight.getD cur 0)
    have hbCurI_le : bCurI ≤ LTree.ceilLog2 k := refGraftCappedBucket_le k Q _
    have hL : bCur.length = bCur0.length ∧ bItems.length = bItems0.length :=
      refGraftBucketScatterModel_lengths k Q leafNext unitWeight unitRoot head bCur0 bItems0 i
    have hpos_eq : bCur.getD bCurI 0 = bOff.getD bCurI 0 +
        ((refGraftWalkLeaf leafNext head i).filter
          fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCurI)).length :=
      (hprev bCurI hbCurI_le).1
    have hcnt_lt : ((refGraftWalkLeaf leafNext head i).filter
        fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCurI)).length <
      ((refGraftWalkLeaf leafNext head k).filter
        fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCurI)).length := by
      obtain ⟨suf, hsuf⟩ := refGraftWalkLeaf_prefix leafNext head hi
      have hfilt1 : [cur].filter (fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCurI)) =
          [cur] := by
        rw [List.filter_cons, decide_eq_true rfl, List.filter_nil]; rfl
      rw [hsuf, refGraftWalkLeaf_succ_right leafNext unitWeight head i,
        List.filter_append, List.filter_append, List.length_append, List.length_append]
      change _ < _ + ([cur].filter _).length + _
      rw [hfilt1, List.length_singleton]; wr_omega
    have hpos_lt_k : bCur.getD bCurI 0 < k := by
      have := (hbOff_disj bCurI hbCurI_le).1; wr_omega
    intro b hb
    wr_set Gi := (refGraftWalkLeaf leafNext head i).filter
      fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)
    have hGi_len_le : Gi.length ≤ ((refGraftWalkLeaf leafNext head k).filter
        fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)).length := by
      obtain ⟨suf, hsuf⟩ := refGraftWalkLeaf_prefix leafNext head (show i ≤ k by wr_omega)
      rw [hsuf, List.filter_append, List.length_append]
      dsimp only [Gi]; wr_omega
    rw [refGraftWalkLeaf_succ_right leafNext unitWeight head i, List.filter_append]
    by_cases hbeq : bCurI = b
    · subst b
      have hpos_eq' : bCur.getD bCurI 0 = bOff.getD bCurI 0 + Gi.length := hpos_eq
      have hcnt_lt' : Gi.length < ((refGraftWalkLeaf leafNext head k).filter
          fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCurI)).length := hcnt_lt
      have hfilt1 : [cur].filter (fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = bCurI)) =
          [cur] := by
        rw [List.filter_cons, decide_eq_true rfl, List.filter_nil]; rfl
      change ((bCur.set bCurI (bCur.getD bCurI 0 + 1)).getD bCurI 0 =
          bOff.getD bCurI 0 + (Gi ++ [cur].filter _).length) ∧
        (((bItems.set (bCur.getD bCurI 0) (unitRoot.getD cur 0)).drop (bOff.getD bCurI 0)).take
          (Gi ++ [cur].filter _).length =
          (Gi ++ [cur].filter _).map (fun cid => unitRoot.getD cid 0))
      rw [hfilt1]
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.map_append, List.map_cons, List.map_nil]
      have hcur_get : (bCur.set bCurI (bCur.getD bCurI 0 + 1)).getD bCurI 0 =
          bOff.getD bCurI 0 + (Gi.length + 1) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL.1]; wr_omega),
          List.getElem_set_self, hpos_eq']; wr_omega
      refine ⟨hcur_get, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_set, hL.2,
          List.length_append, List.length_map, List.length_cons, List.length_nil]
        have := (hbOff_disj bCurI hbCurI_le).1; wr_omega
      · intro j hj1 hj2
        rw [List.getElem_take, List.getElem_drop, List.getElem_set]
        by_cases hj_last : j = Gi.length
        · subst j
          rw [ite_eq_left_iff.mpr fun h => absurd (by wr_omega) h]
          rw [List.getElem_append_right (by rw [List.length_map])]
          simp only [List.length_map, Nat.sub_self]; rfl
        · have hj_lt : j < Gi.length := by
            simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hj2
            wr_omega
          rw [ite_eq_right_iff.mpr fun h => absurd h (by wr_omega)]
          rw [List.getElem_append_left (by rw [List.length_map]; exact hj_lt)]
          have hprev_slice : (bItems.drop (bOff.getD bCurI 0)).take Gi.length =
              Gi.map (fun cid => unitRoot.getD cid 0) := (hprev bCurI hbCurI_le).2
          have hget := congrArg (fun l => l[j]?) hprev_slice
          rw [List.getElem?_eq_getElem (by
              simp only [List.length_take, List.length_drop, hL.2]
              have := (hbOff_disj bCurI hbCurI_le).1; wr_omega),
            List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_lt)] at hget
          have h1 := Option.some.inj hget
          simpa [List.getElem_take, List.getElem_drop] using h1
    · have hfilt0 : [cur].filter (fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)) =
          [] := by
        rw [List.filter_cons, decide_eq_false hbeq, List.filter_nil]; rfl
      change ((bCur.set bCurI (bCur.getD bCurI 0 + 1)).getD b 0 =
          bOff.getD b 0 + (Gi ++ [cur].filter _).length) ∧
        (((bItems.set (bCur.getD bCurI 0) (unitRoot.getD cur 0)).drop (bOff.getD b 0)).take
          (Gi ++ [cur].filter _).length =
          (Gi ++ [cur].filter _).map (fun cid => unitRoot.getD cid 0))
      rw [hfilt0, List.append_nil]
      have hcur_get : (bCur.set bCurI (bCur.getD bCurI 0 + 1)).getD b 0 =
          bOff.getD b 0 + Gi.length := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL.1]; wr_omega),
          List.getElem_set_ne hbeq, ← List.getD_eq_getElem bCur 0 (by rw [hL.1]; wr_omega)]
        exact (hprev b hb).1
      refine ⟨hcur_get, ?_⟩
      have hdisj_pos : ∀ j < Gi.length, bCur.getD bCurI 0 ≠ bOff.getD b 0 + j := by
        intro j hj
        by_cases hlt : bCurI < b
        · have := (hbOff_disj bCurI hbCurI_le).2 b hb hlt; wr_omega
        · have hgt : b < bCurI := by wr_omega
          have := (hbOff_disj b hb).2 bCurI hbCurI_le hgt; wr_omega
      have hprev_slice : (bItems.drop (bOff.getD b 0)).take Gi.length =
          Gi.map (fun cid => unitRoot.getD cid 0) := (hprev b hb).2
      rw [← hprev_slice]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_set, hL.2]
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_set]
        have hj_lt : j < Gi.length := by
          simp only [List.length_take, List.length_drop, List.length_set, hL.2] at hj1; wr_omega
        rw [ite_eq_right_iff.mpr fun h => absurd h (hdisj_pos j hj_lt)]

end

end MinorDecomp.Dyn
