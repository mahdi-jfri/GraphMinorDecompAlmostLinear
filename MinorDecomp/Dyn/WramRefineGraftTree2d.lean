module

public import MinorDecomp.Dyn.WramRefineGraftTree2c
public import MinorDecomp.Dyn.WramRefineGraftTree2b
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 3b-4 (Scaled Bucket Scatter & One-Leaf Bucketing)

Completes the overflow-free scaled bucketing pipeline started in `WramRefineGraftTree2c.lean`:

1. `refGraftBucketScatterScaled`: scatters `unitRoot[cid]` for all `k` units of a leaf into
   contiguous bucket slices of `bItems` using the scaled triple `(Qs, s, lim)` produced by
   `refGraftSumLeafWeightScaled`. Its postcondition matches `refGraftBucketScatterModel` exactly,
   with word bound `2 * cap + 2 ^ Ck + k + 32 < 2 ^ ws` (no `Q` overflow).
2. `refGraftBucketOneLeafScaled`: composes `refGraftSumLeafWeightScaled`, `refGraftZeroRange`,
   `refGraftBucketCountScaled`, `refGraftBucketPrefix`, and `refGraftBucketScatterScaled` for one
   leaf `(head, k)`. Its postcondition matches `refGraftBucketOneLeafModel` exactly in `O(k + 1)`
   time with word bound `3 * cap + 2 ^ Ck + 2 * k + 64 < 2 ^ ws`.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### 1. `refGraftBucketScatterScaled` -/

/-- Scatters each unit's root ID `unitRoot[cid]` into its bucket's contiguous slice of `bItems`
using the scaled triple `(Qs, s, lim)` in `O(k + 1)` time. -/
wram_def refGraftBucketScatterScaled
    (head, k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pBCur, pBItems) {
  cur := head
  i := 0
  while i < k {
    w := mem[pUnitWeight + cur]
    q := Qs / w
    if q < lim {
      lb := mem[pLogTbl + q]
      b := s + lb
    } else {
      b := Ck
    }
    pos := mem[pBCur + b]
    mem[pBCur + b] := pos + 1
    r := mem[pUnitRoot + cur]
    mem[pBItems + pos] := r
    cur := mem[pLeafNext + cur]
    i := i + 1
  }
  return 0
}

structure RefGraftBucketScatterScaledIn where
  head : ℕ
  k : ℕ
  cap : ℕ
  Q : ℕ
  leafNext : List ℕ
  unitWeight : List ℕ
  unitRoot : List ℕ
  logTbl : List ℕ
  bOff : List ℕ
  bCur0 : List ℕ
  bItems0 : List ℕ

def refGraftBucketScatterScaledSpec (ws : ℕ) : Spec RefGraftBucketScatterScaledIn where
  pre := fun d args =>
    let Ck := LTree.ceilLog2 d.k
    let s := refGraftScaleShift d.Q d.cap
    let Qs := d.Q / 2 ^ s
    let lim := 2 ^ (Ck - s)
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ)
      (pBCur : ℕ) (pBItems : ℕ),
      ⌜args = [d.head, d.k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl,
          pBCur, pBItems] ∧
        1 ≤ d.k ∧ 1 ≤ d.cap ∧
        d.Q ≤ 2 ^ Ck * d.cap ∧
        d.leafNext.length = d.unitWeight.length ∧
        d.unitRoot.length = d.leafNext.length ∧
        2 ^ Ck ≤ d.logTbl.length ∧
        (∀ q < 2 ^ Ck, d.logTbl.getD q 0 = Nat.log 2 q) ∧
        Ck + 1 ≤ d.bCur0.length ∧
        d.k ≤ d.bItems0.length ∧
        (∀ b ≤ Ck, d.bCur0.getD b 0 = d.bOff.getD b 0) ∧
        (∀ b ≤ Ck,
          let cntB := ((refGraftWalkLeaf d.leafNext d.head d.k).filter
            fun cid => decide (refGraftCappedBucket d.k d.Q (d.unitWeight.getD cid 0) = b)).length
          d.bOff.getD b 0 + cntB ≤ d.k ∧
          ∀ b' ≤ Ck, b < b' → d.bOff.getD b 0 + cntB ≤ d.bOff.getD b' 0) ∧
        (∀ cid ∈ refGraftWalkLeaf d.leafNext d.head d.k,
          cid < d.leafNext.length ∧ 1 ≤ d.unitWeight.getD cid 0 ∧
          d.unitWeight.getD cid 0 ≤ d.cap) ∧
        2 * d.cap + 2 ^ Ck + d.k + 32 < 2 ^ ws⌝ *
      Assn.list pLeafNext d.leafNext *
      Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot *
      Assn.list pLogTbl d.logTbl *
      Assn.list pBCur d.bCur0 *
      Assn.list pBItems d.bItems0
  post := fun d args o =>
    let Ck := LTree.ceilLog2 d.k
    let s := refGraftScaleShift d.Q d.cap
    let Qs := d.Q / 2 ^ s
    let lim := 2 ^ (Ck - s)
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ)
      (pBCur : ℕ) (pBItems : ℕ),
      let res := refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
        d.head d.bCur0 d.bItems0 d.k
      ⌜args = [d.head, d.k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl,
          pBCur, pBItems] ∧ o = 0⌝ *
      Assn.list pLeafNext d.leafNext *
      Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot *
      Assn.list pLogTbl d.logTbl *
      Assn.list pBCur res.2.1 *
      Assn.list pBItems res.2.2

private irreducible_def RefGraftBucketScatterScaledInv (d : RefGraftBucketScatterScaledIn)
    (i cur : ℕ) (bCur bItems : List ℕ) : Prop :=
  i ≤ d.k ∧
  (cur, bCur, bItems) =
    refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot d.head d.bCur0 d.bItems0 i

set_option maxHeartbeats 800000 in
theorem refGraftBucketScatterScaled_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBucketScatterScaled) :
    Meets ws prog f ((refGraftBucketScatterScaledSpec ws).withCost fun d _ => 130 * d.k + 35) := by
  sep_enter d with hk1 hcap1 hQle hlen1 hlen2 hlogL hlogSpec hcurL hitemsL hbOffEq hbOffDisj hdom hws
  sep_words
  wr_set Ck := LTree.ceilLog2 d.k
  wr_set s := refGraftScaleShift d.Q d.cap
  wr_set Qs := d.Q / 2 ^ s
  wr_set lim := 2 ^ (Ck - s)
  obtain ⟨hs_le, hQs_lt, _⟩ := refGraftScaleShift_props hcap1 hQle
  have hlim_le : lim ≤ 2 ^ Ck := Nat.pow_le_pow_right (by wr_omega) (Nat.sub_le Ck s)
  have hP_pos : 0 < 2 ^ Ck := Nat.two_pow_pos Ck
  have hlog_pos : 0 < d.logTbl.length := lt_of_lt_of_le hP_pos hlogL
  have hpN_end : 0 < d.leafNext.length → pLeafNext + d.leafNext.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpW_end : 0 < d.unitWeight.length → pUnitWeight + d.unitWeight.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpR_end : 0 < d.unitRoot.length → pUnitRoot + d.unitRoot.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpL_end : 0 < d.logTbl.length → pLogTbl + d.logTbl.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  have hpC_end : 0 < d.bCur0.length → pBCur + d.bCur0.length ≤ 2 ^ ws :=
    fun h => hwords_5 (List.ne_nil_of_length_pos h)
  have hpI_end : 0 < d.bItems0.length → pBItems + d.bItems0.length ≤ 2 ^ ws :=
    fun h => hwords_6 (List.ne_nil_of_length_pos h)
  sep_step -- cur := head
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.head, d.k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pBCur, pBItems,
       st.1, st.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      RefGraftBucketScatterScaledInv d st.2.1 st.1 st.2.2.1 st.2.2.2.1,
      130 * (d.k - st.2.1) + 12,
      [Assn.list pLeafNext d.leafNext, Assn.list pUnitWeight d.unitWeight,
       Assn.list pUnitRoot d.unitRoot, Assn.list pLogTbl d.logTbl,
       Assn.list pBCur st.2.2.1, Assn.list pBItems st.2.2.2.1]⟩ : SInv))
    (fun st => d.k - st.2.1)
    from (d.head, 0, d.bCur0, d.bItems0, 0, 0, 0, 0, 0, 0)
    with ⟨cur, i, bCur, bItems, w0, q0, lb0, b0, pos0, r0⟩
  · rw [RefGraftBucketScatterScaledInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_lt : i < d.k := by wr_omega
    have hL := refGraftBucketScatterModel_lengths d.k d.Q d.leafNext d.unitWeight d.unitRoot
      d.head d.bCur0 d.bItems0 i
    have hcur_len : bCur.length = d.bCur0.length := by
      have h1 : bCur = (refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
          d.head d.bCur0 d.bItems0 i).2.1 := congrArg (fun p => p.2.1) hst_eq
      rw [h1, hL.1]
    have hitems_len : bItems.length = d.bItems0.length := by
      have h1 : bItems = (refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
          d.head d.bCur0 d.bItems0 i).2.2 := congrArg (fun p => p.2.2) hst_eq
      rw [h1, hL.2]
    have hcur_sw : cur = (refGraftSumWalkModel d.leafNext d.unitWeight d.head i).2 := by
      have h1 : cur = (refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
          d.head d.bCur0 d.bItems0 i).1 := congrArg Prod.fst hst_eq
      rw [h1, refGraftBucketScatterModel_cur]
    have hcur_eq : cur = (refGraftWalkLeaf d.leafNext d.head d.k).getD i 0 := by
      rw [hcur_sw]
      exact refGraftSumWalkModel_cur_eq d.leafNext d.unitWeight d.head d.k i hi_lt
    have hcur_mem : cur ∈ refGraftWalkLeaf d.leafNext d.head d.k := by
      rw [hcur_eq, List.getD_eq_getElem _ _ (by rw [refGraftWalkLeaf_length]; exact hi_lt)]
      exact List.getElem_mem _
    obtain ⟨hcur_lt, hw_pos, hw_cap⟩ := hdom cur hcur_mem
    have hw_get : d.unitWeight.getD cur 0 = d.unitWeight[cur]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have hr_get : d.unitRoot.getD cur 0 = d.unitRoot[cur]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have hn_get : d.leafNext.getD cur 0 = d.leafNext[cur]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    wr_set wVal := d.unitWeight[cur]'(by wr_omega)
    have hwVal_pos : 1 ≤ wVal := by rw [← hw_get]; exact hw_pos
    have hwVal_cap : wVal ≤ d.cap := by rw [← hw_get]; exact hw_cap
    wr_set bVal := refGraftCappedBucket d.k d.Q wVal
    have hbucket_eq := refGraftCappedBucket_eq_scaled hk1 hcap1 hwVal_pos hwVal_cap hQle
    have hbVal_le : bVal ≤ Ck := refGraftCappedBucket_le d.k d.Q wVal
    have hpos_spec := (refGraftBucketScatterModel_spec d.k d.Q d.leafNext d.unitWeight d.unitRoot
      d.bOff d.bCur0 d.bItems0 d.head hcurL hitemsL hbOffEq hbOffDisj i hi_le bVal hbVal_le).1
    have hpos_lt_k : bCur[bVal]'(by wr_omega) < d.k := by
      have h1 : bCur = (refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
          d.head d.bCur0 d.bItems0 i).2.1 := congrArg (fun p => p.2.1) hst_eq
      rw [← h1, List.getD_eq_getElem _ _ (by wr_omega)] at hpos_spec
      obtain ⟨suf, hsuf⟩ := refGraftWalkLeaf_prefix d.leafNext d.head (show i + 1 ≤ d.k by wr_omega)
      have hcnt_lt : ((refGraftWalkLeaf d.leafNext d.head i).filter
          fun cid => decide (refGraftCappedBucket d.k d.Q (d.unitWeight.getD cid 0) = bVal)).length <
        ((refGraftWalkLeaf d.leafNext d.head d.k).filter
          fun cid => decide (refGraftCappedBucket d.k d.Q (d.unitWeight.getD cid 0) = bVal)).length := by
        have hfilt1 : [cur].filter
            (fun cid => decide (refGraftCappedBucket d.k d.Q (d.unitWeight.getD cid 0) = bVal)) =
            [cur] := by
          rw [List.filter_cons, hw_get, decide_eq_true rfl, List.filter_nil]; rfl
        rw [hsuf, refGraftWalkLeaf_succ_right d.leafNext d.unitWeight d.head i, ← hcur_sw,
          List.filter_append, List.filter_append, List.length_append, List.length_append,
          hfilt1, List.length_singleton]
        wr_omega
      have hbd := (hbOffDisj bVal hbVal_le).1
      wr_omega
    have hpW_c : pUnitWeight + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pUnitWeight) (hpW_end (by wr_omega))
    have hpR_c : pUnitRoot + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pUnitRoot) (hpR_end (by wr_omega))
    have hpN_c : pLeafNext + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcur_lt pLeafNext) (hpN_end (by wr_omega))
    have hpC_b : pBCur + bVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pBCur) (hpC_end (by wr_omega))
    wr_set posVal := bCur[bVal]'(by wr_omega)
    have hpI_p : pBItems + posVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pBItems) (hpI_end (by wr_omega))
    sep_step -- w := mem[pUnitWeight + cur]
    have hw1 : w = wVal := hw; subst hw1
    sep_step -- q := Qs / w
    sep_step -- if q < lim
    · have hq_lt_lim : Qs / wVal < lim := by wr_omega
      have hq_lt_P : Qs / wVal < 2 ^ Ck := lt_of_lt_of_le hq_lt_lim hlim_le
      have hq_lt_log : Qs / wVal < d.logTbl.length := lt_of_lt_of_le hq_lt_P hlogL
      have hpL_q : pLogTbl + (Qs / wVal) < 2 ^ ws :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq_lt_log pLogTbl) (hpL_end hlog_pos)
      have hlb_eq : d.logTbl[Qs / wVal]'hq_lt_log = Nat.log 2 (Qs / wVal) := by
        rw [← List.getD_eq_getElem d.logTbl 0 hq_lt_log]; exact hlogSpec _ hq_lt_P
      have hb_eq : s + d.logTbl[Qs / wVal]'hq_lt_log = bVal := by
        rw [hlb_eq]; dsimp only [Qs, s, lim, Ck] at hq_lt_lim ⊢
        simpa only [hq_lt_lim, ↓reduceIte] using hbucket_eq
      sep_step -- seq_assoc
      sep_step -- lb := mem[pLogTbl + q]
      have hlb1 : lb = d.logTbl[Qs / wVal]'hq_lt_log := hlb; subst hlb1
      have hb_ws : s + d.logTbl[Qs / wVal]'hq_lt_log < 2 ^ ws := by rw [hb_eq]; wr_omega
      sep_step -- b := s + lb
      have hb1 : b = bVal := hb.trans hb_eq; subst hb1
      sep_step -- pos := mem[pBCur + b]
      sep_step -- mem[pBCur + b] := pos + 1
      sep_step -- r := mem[pUnitRoot + cur]
      sep_step -- mem[pBItems + pos] := r
      sep_step -- cur := mem[pLeafNext + cur]
      have hinv' : RefGraftBucketScatterScaledInv d (i + 1) (d.leafNext[cur]'(by wr_omega))
          (bCur.set bVal (posVal + 1)) (bItems.set posVal (d.unitRoot[cur]'(by wr_omega))) := by
        rw [RefGraftBucketScatterScaledInv_def]; dsimp only [refGraftBucketScatterModel]
        rw [← hst_eq, hw_get, hr_get, hn_get, List.getD_eq_getElem bCur 0 (by wr_omega)]
        exact ⟨by wr_omega, rfl⟩
      sep_step -- i := i + 1
    · have hq_ge_lim : ¬ Qs / wVal < lim := by wr_omega
      have hb_eq : Ck = bVal := by
        dsimp only [Qs, s, lim, Ck] at hq_ge_lim ⊢
        simpa only [hq_ge_lim, ↓reduceIte] using hbucket_eq
      sep_step -- b := Ck
      rw [hb_eq]
      sep_step -- pos := mem[pBCur + b]
      sep_step -- mem[pBCur + b] := pos + 1
      sep_step -- r := mem[pUnitRoot + cur]
      sep_step -- mem[pBItems + pos] := r
      sep_step -- cur := mem[pLeafNext + cur]
      have hinv' : RefGraftBucketScatterScaledInv d (i + 1) (d.leafNext[cur]'(by wr_omega))
          (bCur.set bVal (posVal + 1)) (bItems.set posVal (d.unitRoot[cur]'(by wr_omega))) := by
        rw [RefGraftBucketScatterScaledInv_def]; dsimp only [refGraftBucketScatterModel]
        rw [← hst_eq, hw_get, hr_get, hn_get, List.getD_eq_getElem bCur 0 (by wr_omega)]
        exact ⟨by wr_omega, rfl⟩
      sep_step -- i := i + 1
  · rw [RefGraftBucketScatterScaledInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_eq : i = d.k := by wr_omega
    subst hi_eq
    have h2 : bCur = (refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
        d.head d.bCur0 d.bItems0 d.k).2.1 := congrArg (fun p => p.2.1) hst_eq
    have h3 : bItems = (refGraftBucketScatterModel d.k d.Q d.leafNext d.unitWeight d.unitRoot
        d.head d.bCur0 d.bItems0 d.k).2.2 := congrArg (fun p => p.2.2) hst_eq
    subst h2; subst h3
    sep_step -- return 0
  · rw [RefGraftBucketScatterScaledInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 2. `refGraftBucketOneLeafScaled` -/

/-- Overflow-free scaled bucketing for one leaf `(head, k)` in `O(k + 1)` time.
Returns `Ck = ceilLog2 k`. -/
wram_def refGraftBucketOneLeafScaled
    (sumP zeroP countP prefP scatP : ℕ)
    (head, k, cap, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
     pBCount, pBOff, pBCur, pBItems) {
  if k < 2 {
    Ck := 0
    P := 1
  } else {
    lg := mem[pLogTbl + (k - 1)]
    Ck := lg + 1
    P := 1 <<< Ck
  }
  _u := sumP(head, k, cap, P, pLeafNext, pUnitWeight, pOut3)
  Qs := mem[pOut3 + 0]
  s := mem[pOut3 + 1]
  lim := mem[pOut3 + 2]
  _u := zeroP(Ck + 1, pBCount)
  _u := countP(head, k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pLogTbl, pBCount)
  _u := prefP(Ck + 1, pBCount, pBOff, pBCur)
  _u := scatP(head, k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pBCur, pBItems)
  return Ck
}

structure RefGraftBucketLeafScaledIn where
  head : ℕ
  k : ℕ
  cap : ℕ
  leafNext : List ℕ
  unitWeight : List ℕ
  unitRoot : List ℕ
  logTbl : List ℕ
  out3 : List ℕ
  bCount0 : List ℕ
  bOff0 : List ℕ
  bCur0 : List ℕ
  bItems0 : List ℕ

irreducible_def RefGraftBucketLeafScaledValid (ws : ℕ) (d : RefGraftBucketLeafScaledIn) : Prop :=
  1 ≤ d.k ∧
  1 ≤ d.cap ∧
  d.leafNext.length = d.unitWeight.length ∧
  d.unitRoot.length = d.leafNext.length ∧
  2 ^ LTree.ceilLog2 d.k ≤ d.logTbl.length ∧
  (∀ q < d.logTbl.length, d.logTbl.getD q 0 = Nat.log 2 q) ∧
  d.out3.length = 3 ∧
  LTree.ceilLog2 d.k + 1 ≤ d.bCount0.length ∧
  LTree.ceilLog2 d.k + 1 ≤ d.bOff0.length ∧
  LTree.ceilLog2 d.k + 1 ≤ d.bCur0.length ∧
  d.k ≤ d.bItems0.length ∧
  (∀ cid ∈ refGraftWalkLeaf d.leafNext d.head d.k,
    cid < d.leafNext.length ∧ 1 ≤ d.unitWeight.getD cid 0 ∧ d.unitWeight.getD cid 0 ≤ d.cap) ∧
  3 * d.cap + 2 ^ LTree.ceilLog2 d.k + 2 * d.k + 64 < 2 ^ ws

def refGraftBucketOneLeafScaledSpec (ws : ℕ) : Spec RefGraftBucketLeafScaledIn where
  pre := fun d args =>
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ) (pOut3 : ℕ)
      (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ),
      ⌜args = [d.head, d.k, d.cap, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
          pBCount, pBOff, pBCur, pBItems] ∧ RefGraftBucketLeafScaledValid ws d⌝ *
      Assn.list pLeafNext d.leafNext * Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl d.logTbl *
      Assn.list pOut3 d.out3 *
      Assn.list pBCount d.bCount0 * Assn.list pBOff d.bOff0 *
      Assn.list pBCur d.bCur0 * Assn.list pBItems d.bItems0
  post := fun d args o =>
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ) (pOut3 : ℕ)
      (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (out3' : List ℕ),
      let res := refGraftBucketOneLeafModel d.head d.k d.leafNext d.unitWeight d.unitRoot
        d.bCount0 d.bOff0 d.bCur0 d.bItems0
      ⌜args = [d.head, d.k, d.cap, pLeafNext, pUnitWeight, pUnitRoot, pLogTbl, pOut3,
          pBCount, pBOff, pBCur, pBItems] ∧ o = res.1 ∧ out3'.length = 3⌝ *
      Assn.list pLeafNext d.leafNext * Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl d.logTbl *
      Assn.list pOut3 out3' *
      Assn.list pBCount res.2.2.1 * Assn.list pBOff res.2.2.2.1 *
      Assn.list pBCur res.2.2.2.2.1 * Assn.list pBItems res.2.2.2.2.2

private lemma walk_sum_le_mul {leafNext unitWeight : List ℕ} {head cap : ℕ} :
    ∀ k, (∀ cid ∈ refGraftWalkLeaf leafNext head k, unitWeight.getD cid 0 ≤ cap) →
      ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum ≤ k * cap := by
  intro k; induction k generalizing head with
  | zero => intro _; simp [refGraftWalkLeaf]
  | succ k ih =>
    intro hle
    simp only [refGraftWalkLeaf, List.map_cons, List.sum_cons]
    have h1 : unitWeight.getD head 0 ≤ cap := hle head (List.mem_cons_self ..)
    have h2 := ih (head := leafNext.getD head 0) (fun cid hc => hle cid (List.mem_cons_of_mem _ hc))
    rw [Nat.succ_mul]; wr_omega

private lemma t2d_se_hide_Q {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE ws p names l c Hs s Qpost) :
    SE ws p names l c Hs s Q :=
  h Q rfl

private lemma t2d_se_with_tail_if {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s1 t : Stmt} {Q : Outcome → Regs → Assn}
    (vCk vP : ℕ) (c' : ℤ)
    (htail : ∀ vLg : ℕ, SE ws p names (((l.set 12 vCk).set 13 vP).set 14 vLg) c' Hs t Q)
    (hmain : (∀ (vLg : ℕ) (c'' : ℤ), c' ≤ c'' →
      SE ws p names (((l.set 12 vCk).set 13 vP).set 14 vLg) c'' Hs t Q) →
      SE ws p names l c Hs (.seq s1 t) Q) :
    SE ws p names l c Hs (.seq s1 t) Q :=
  hmain (fun vLg _ hc => (htail vLg).credits_le hc)

set_option maxHeartbeats 1200000 in
theorem refGraftBucketOneLeafScaled_meets {ws : ℕ} {prog : Program}
    {f sumP zeroP countP prefP scatP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBucketOneLeafScaled sumP zeroP countP prefP scatP))
    (hsum : Meets ws prog sumP ((refGraftSumLeafWeightScaledSpec ws).withCost fun d _ => 170 * d.k + 60))
    (hzero : Meets ws prog zeroP ((refGraftZeroRangeSpec ws).withCost fun (len, _) _ => 25 * len + 25))
    (hcnt : Meets ws prog countP ((refGraftBucketCountScaledSpec ws).withCost fun d _ => 110 * d.k + 35))
    (hpref : Meets ws prog prefP ((refGraftBucketPrefixSpec ws).withCost fun d _ => 55 * d.nB + 30))
    (hscat : Meets ws prog scatP ((refGraftBucketScatterScaledSpec ws).withCost fun d _ => 130 * d.k + 35)) :
    Meets ws prog f ((refGraftBucketOneLeafScaledSpec ws).withCost fun d _ => 530 * d.k + 350) := by
  sep_enter d with hvalid
  refine t2d_se_hide_Q fun Qpost hQpost => ?_
  rw [RefGraftBucketLeafScaledValid_def] at hvalid
  rcases hvalid with ⟨hk1, hcap1, hlen1, hlen2, hlogL, hlogSpec, houtL,
    hbcL, hboL, hbuL, hbiL, hdom, hws⟩
  sep_words
  wr_set Q := ((refGraftWalkLeaf d.leafNext d.head d.k).map fun cid => d.unitWeight.getD cid 0).sum
  wr_set Ck := LTree.ceilLog2 d.k
  wr_set P := 2 ^ Ck
  wr_set s := refGraftScaleShift Q d.cap
  wr_set Qs := Q / 2 ^ s
  wr_set lim := 2 ^ (Ck - s)
  have hCk_le_k : Ck ≤ d.k := by
    have h1 := LTree.ceilLog2_le_log_add_one d.k
    have h2 : Nat.log 2 d.k < d.k := Nat.log_lt_self 2 (by wr_omega)
    wr_omega
  have hk_le_P : d.k ≤ P := LTree.le_two_pow_ceilLog2 d.k hk1
  have hQ_le_kcap : Q ≤ d.k * d.cap := walk_sum_le_mul d.k (fun cid hc => (hdom cid hc).2.2)
  have hQ_le : Q ≤ P * d.cap := le_trans hQ_le_kcap (Nat.mul_le_mul_right d.cap hk_le_P)
  have hpL_end : pLogTbl + d.logTbl.length ≤ 2 ^ ws :=
    hwords_4 (List.ne_nil_of_length_pos (by have := Nat.two_pow_pos Ck; wr_omega))
  have hpO_end : pOut3 + 3 ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega : 0 < d.out3.length)); wr_omega
  have hpO0 : pOut3 + 0 < 2 ^ ws := by wr_omega
  have hpO1 : pOut3 + 1 < 2 ^ ws := by wr_omega
  have hpO2 : pOut3 + 2 < 2 ^ ws := by wr_omega
  have hCk_lt_ws : Ck < ws := by
    by_contra hge
    have hge' : ws ≤ Ck := by wr_omega
    have hpow : 2 ^ ws ≤ 2 ^ Ck := Nat.pow_le_pow_right (by decide) hge'
    wr_omega
  wr_set bcZ := List.replicate (Ck + 1) 0 ++ d.bCount0.drop (Ck + 1)
  have hbcZL : bcZ.length = d.bCount0.length := by
    simp only [bcZ, List.length_append, List.length_replicate, List.length_drop]; wr_omega
  have hbcZ0 : ∀ b ≤ Ck, bcZ.getD b 0 = 0 := fun b hb => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    dsimp only [bcZ]
    rw [List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate]
  wr_set bc := (refGraftBucketCountModel d.k Q d.leafNext d.unitWeight d.head bcZ d.k).2
  have hbc_len : bc.length = d.bCount0.length := by rw [refGraftBucketCountModel_length, hbcZL]
  have hbc_sum : ((List.range (Ck + 1)).map fun j => bc.getD j 0).sum = d.k :=
    refGraftBucketCounts_sum_eq (by wr_omega) hbcZ0
  have hprefL := refGraftBucketPrefixModel_lengths bc d.bOff0 d.bCur0 (Ck + 1)
  have hprefGet := refGraftBucketPrefixModel_get (bCount := bc) (bOff0 := d.bOff0) (bCur0 := d.bCur0)
    hboL hbuL (Ck + 1) le_rfl
  wr_set bo := (refGraftBucketPrefixModel bc (Ck + 1) (0, d.bOff0, d.bCur0)).2.1
  wr_set bcurInit := (refGraftBucketPrefixModel bc (Ck + 1) (0, d.bOff0, d.bCur0)).2.2
  have hbc_spec := refGraftBucketCountModel_spec d.k Q d.leafNext d.unitWeight bcZ d.head
    (by wr_omega) hbcZ0 d.k le_rfl
  have hrange_split : ∀ {a b : ℕ}, a ≤ b →
      ((List.range a).map fun j => bc.getD j 0).sum +
        ((List.range (b - a)).map fun j => bc.getD (a + j) 0).sum =
      ((List.range b).map fun j => bc.getD j 0).sum := by
    intro a b hab
    have h1 : List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
      induction b with
      | zero => have ha0 : a = 0 := (by wr_omega); subst ha0; simp
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; simp
        · have hab' : a ≤ b := by wr_omega
          have hsub : b + 1 - a = (b - a) + 1 := by wr_omega
          rw [List.range_succ, ih hab', hsub, List.range_succ, List.map_append,
            List.map_singleton, List.append_assoc]
          congr 2; congr 1; wr_omega
    conv_rhs => rw [h1, List.map_append, List.sum_append, List.map_map]
    rfl
  have hdisj : ∀ b ≤ Ck,
      let cntB := ((refGraftWalkLeaf d.leafNext d.head d.k).filter
        fun cid => decide (refGraftCappedBucket d.k Q (d.unitWeight.getD cid 0) = b)).length
      bo.getD b 0 + cntB ≤ d.k ∧
      ∀ b' ≤ Ck, b < b' → bo.getD b 0 + cntB ≤ bo.getD b' 0 := by
    intro b hb
    have hbo_b := (hprefGet b (by wr_omega)).1
    have hcnt_b := hbc_spec b hb
    have hsum_b1 : ((List.range b).map fun j => bc.getD j 0).sum + bc.getD b 0 =
        ((List.range (b + 1)).map fun j => bc.getD j 0).sum := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    refine ⟨?_, fun b' hb' hlt => ?_⟩
    · have h1 := hrange_split (show b + 1 ≤ Ck + 1 by wr_omega)
      rw [hbo_b, ← hcnt_b, hsum_b1]; wr_omega
    · have hbo_b' := (hprefGet b' (by wr_omega)).1
      have h1 := hrange_split (show b + 1 ≤ b' by wr_omega)
      rw [hbo_b, hbo_b', ← hcnt_b, hsum_b1]; wr_omega
  have hbcur_eq : ∀ b ≤ Ck, bcurInit.getD b 0 = bo.getD b 0 := fun b hb => by
    rw [(hprefGet b (by wr_omega)).1, (hprefGet b (by wr_omega)).2]
  have hlogP : ∀ q < 2 ^ LTree.ceilLog2 d.k, d.logTbl.getD q 0 = Nat.log 2 q := fun q hq =>
    hlogSpec q (by dsimp only [P, Ck] at hlogL; wr_omega)
  have hbcurInit_len : LTree.ceilLog2 d.k + 1 ≤ bcurInit.length := by
    dsimp only [bcurInit]; rw [hprefL.2]; exact hbuL
  have hws_sum : 3 * d.cap + 2 ^ LTree.ceilLog2 d.k + d.k + 32 < 2 ^ ws := by
    dsimp only [P, Ck] at hws; wr_omega
  have hws_cnt : 2 * d.cap + 2 ^ LTree.ceilLog2 d.k + d.k + 32 < 2 ^ ws := by
    dsimp only [P, Ck] at hws; wr_omega
  have hshl_ws : 1 <<< Ck < 2 ^ ws := by
    rw [Nat.one_shiftLeft]; dsimp only [P] at hws; wr_omega
  refine t2d_se_with_tail_if Ck P ((530 * d.k + 320 : ℕ) : ℤ) (fun vLg => ?_) fun htail => ?_
  · dsimp only [List.set]
    sep_step from ((⟨d.head, d.k, d.cap, d.leafNext, d.unitWeight, d.out3⟩ : RefGraftSumScaledIn))
    sep_step -- Qs := mem[pOut3 + 0]
    sep_step -- s := mem[pOut3 + 1]
    sep_step -- lim := mem[pOut3 + 2]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hQs_1 hs_1 hlim_1
    sep_step from ((Ck + 1, d.bCount0))
    sep_step from ((⟨d.head, d.k, d.cap, Q, d.leafNext, d.unitWeight, d.logTbl, bcZ⟩ :
      RefGraftBucketCountScaledIn))
    sep_step from ((⟨Ck + 1, bc, d.bOff0, d.bCur0⟩ : RefGraftBucketPrefixIn))
    sep_step from ((⟨d.head, d.k, d.cap, Q, d.leafNext, d.unitWeight, d.unitRoot, d.logTbl,
      bo, bcurInit, d.bItems0⟩ : RefGraftBucketScatterScaledIn))
    subst hQpost
    sep_step -- return Ck
  · sep_step -- if k < 2
    · have hk_eq1 : d.k = 1 := by wr_omega
      have hCk0 : 0 = LTree.ceilLog2 d.k := by dsimp only [LTree.ceilLog2]; rw [hk_eq1]; rfl
      have hP1 : 1 = 2 ^ LTree.ceilLog2 d.k := by rw [← hCk0]; rfl
      sep_step -- seq_assoc
      sep_step -- Ck := 0
      sep_step -- P := 1
      dsimp only [List.set] at htail
      rw [show Ck = 0 from hCk0.symm, show P = 1 from hP1.symm] at htail
      refine htail 0 _ ?_
      wr_omega
    · have hk_ge2 : 2 ≤ d.k := by wr_omega
      have hCk_eq : Nat.log 2 (d.k - 1) + 1 = LTree.ceilLog2 d.k := by
        dsimp only [LTree.ceilLog2]; rw [ite_eq_right_iff.mpr fun h => by wr_omega]
      have hkm1_lt : d.k - 1 < d.logTbl.length := by wr_omega
      have hpL_km1 : pLogTbl + (d.k - 1) < 2 ^ ws := by wr_omega
      have hlg_val : d.logTbl[d.k - 1]'hkm1_lt = Nat.log 2 (d.k - 1) := by
        have h1 := hlogSpec (d.k - 1) hkm1_lt
        rwa [List.getD_eq_getElem _ _ hkm1_lt] at h1
      sep_step -- seq_assoc
      sep_step -- lg := mem[pLogTbl + (k - 1)]
      have hlg1 : lg = Nat.log 2 (d.k - 1) := by rw [hlg, hlg_val]
      subst hlg1
      sep_step -- seq_assoc
      sep_step -- Ck := lg + 1
      have hCk1_eq : Ck_1 = Ck := hCk_1.trans hCk_eq; subst hCk1_eq
      sep_step -- P := 1 <<< Ck
      rw [Nat.one_shiftLeft]
      dsimp only [List.set] at htail
      refine htail (Nat.log 2 (d.k - 1)) _ ?_
      wr_omega

end

end MinorDecomp.Dyn
