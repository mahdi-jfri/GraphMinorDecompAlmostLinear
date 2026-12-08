module

public import MinorDecomp.Dyn.WramRefineGraftTree2b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 3b-3 (Overflow-Free 2-Word Scaled Bucketing)

Implements overflow-free Word-RAM steps that sum the weights of a leaf and count its units in
each capped bucket. The counts are **exactly** those of the pure model `refGraftBucketCountModel`
(`WramRefineGraftTree2a`), and no step ever forms the unscaled sum
`Q = ∑_{cid} unitWeight[cid]` (which can reach `k * cap`) in a single word:

1. `refGraftCappedBucket_eq_scaled`: proves that with `s = if Q < 2 * cap then 0 else Nat.log 2 (Q / (2 * cap)) + 1`,
   `Q_s = Q / 2 ^ s < 2 * cap`, and `lim = 2 ^ (Ck - s)`, for every `1 ≤ w ≤ cap` with `w ≤ Q`,
   `(if Q_s / w < lim then s + Nat.log 2 (Q_s / w) else Ck) = refGraftCappedBucket k Q w`.
2. `refGraftSumLeafWeightScaled`: accumulates `Q = qHi * (2 * cap) + qLo` (`qLo < 2 * cap`) over
   the `k` components of a leaf and halves `(qHi, qLo)` until `qHi = 0`, writing `[Q_s, s, lim]`
   to a 3-word scratch buffer in `O(k + 1)` time with all intermediates `< 3 * cap + 2 ^ Ck`.
3. `refGraftBucketCountScaled`: computes each component's bucket using `(Q_s, s, lim)` and
   `logTbl[0..2^Ck)`, producing the exact list of `refGraftBucketCountModel` in `O(k + 1)` time.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ## Section 1: Pure Exactness of 2-Word Halving Scaled Bucketing -/

section RefGraftScaledBucketMath

/-- Number of halvings `s` needed to bring `Q` strictly below `2 * cap`. -/
def refGraftScaleShift (Q cap : ℕ) : ℕ :=
  if Q < 2 * cap then 0 else Nat.log 2 (Q / (2 * cap)) + 1

private lemma nat_log_two_div_pow {m s : ℕ} (h : 2 ^ s ≤ m) :
    s + Nat.log 2 (m / 2 ^ s) = Nat.log 2 m := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    have hm2 : 2 ≤ m := le_trans (by
      have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by wr_omega)
      rw [Nat.pow_succ]; wr_omega) h
    have hdiv_ge : 2 ^ s ≤ m / 2 := by
      rw [Nat.le_div_iff_mul_le (by wr_omega)]
      rwa [← Nat.pow_succ]
    have hdiv_eq : m / 2 ^ (s + 1) = (m / 2) / 2 ^ s := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hdiv_eq, show s + 1 + Nat.log 2 (m / 2 / 2 ^ s) = 1 + (s + Nat.log 2 (m / 2 / 2 ^ s)) by wr_omega,
      ih hdiv_ge, Nat.log_div_base 2 m]
    have hlog_pos : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by wr_omega) (by simpa using hm2)
    wr_omega

/-- Basic bounds for `s = refGraftScaleShift Q cap` when `1 ≤ cap` and `Q ≤ 2 ^ Ck * cap`. -/
lemma refGraftScaleShift_props {Q cap Ck : ℕ} (hcap : 1 ≤ cap) (hQ : Q ≤ 2 ^ Ck * cap) :
    let s := refGraftScaleShift Q cap
    s ≤ Ck ∧ Q / 2 ^ s < 2 * cap ∧ (0 < s → cap ≤ Q / 2 ^ s) := by
  intro s
  by_cases hlt : Q < 2 * cap
  · have hs0 : s = 0 := by dsimp only [s, refGraftScaleShift]; simp only [hlt, ↓reduceIte]
    rw [hs0, Nat.pow_zero, Nat.div_one]
    exact ⟨Nat.zero_le _, hlt, fun h => by wr_omega⟩
  · have hs_eq : s = Nat.log 2 (Q / (2 * cap)) + 1 := by
      dsimp only [s, refGraftScaleShift]; simp only [hlt, ↓reduceIte]
    rw [hs_eq]
    have hqHi_pos : 1 ≤ Q / (2 * cap) := Nat.div_pos (by wr_omega) (by wr_omega)
    have hqHi_lt : Q / (2 * cap) < 2 ^ Ck := by
      rw [Nat.div_lt_iff_lt_mul (by wr_omega)]
      have h1 : 0 < 2 ^ Ck := Nat.pow_pos (by wr_omega)
      wr_nlinarith
    have hlog_lt : Nat.log 2 (Q / (2 * cap)) < Ck :=
      Nat.log_lt_of_lt_pow (by wr_omega) hqHi_lt
    have hpow_gt : Q / (2 * cap) < 2 ^ (Nat.log 2 (Q / (2 * cap)) + 1) :=
      Nat.lt_pow_succ_log_self (by wr_omega) _
    have hpow_le : 2 ^ (Nat.log 2 (Q / (2 * cap))) ≤ Q / (2 * cap) :=
      Nat.pow_log_le_self 2 (by wr_omega)
    refine ⟨by wr_omega, ?_, fun _ => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by wr_omega))]
      have h1 : Q < 2 ^ (Nat.log 2 (Q / (2 * cap)) + 1) * (2 * cap) :=
        (Nat.div_lt_iff_lt_mul (by wr_omega)).mp hpow_gt
      wr_linarith
    · rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by wr_omega))]
      have h1 : 2 ^ (Nat.log 2 (Q / (2 * cap))) * (2 * cap) ≤ Q :=
        (Nat.le_div_iff_mul_le (by wr_omega)).mp hpow_le
      rw [Nat.pow_succ]; wr_linarith

/-- Exact equality between the scaled bucket formula `(Q_s, s, lim)` and `refGraftCappedBucket k Q w`. -/
lemma refGraftCappedBucket_eq_scaled {k Q cap w : ℕ}
    (_hk : 1 ≤ k) (hcap : 1 ≤ cap) (hw1 : 1 ≤ w) (hw_cap : w ≤ cap)
    (hQ_le : Q ≤ 2 ^ LTree.ceilLog2 k * cap) :
    let Ck := LTree.ceilLog2 k
    let s := refGraftScaleShift Q cap
    let Qs := Q / 2 ^ s
    let lim := 2 ^ (Ck - s)
    (if Qs / w < lim then s + Nat.log 2 (Qs / w) else Ck) = refGraftCappedBucket k Q w := by
  intro Ck s Qs lim
  obtain ⟨hs_le, _, hs_ge⟩ := refGraftScaleShift_props hcap hQ_le
  have hdiv : Qs / w = (Q / w) / 2 ^ s := by
    dsimp only [Qs]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hlt_iff : Qs / w < lim ↔ Q / w < 2 ^ Ck := by
    rw [hdiv]
    dsimp only [lim]
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by wr_omega)), ← Nat.pow_add, Nat.sub_add_cancel hs_le]
  unfold refGraftCappedBucket
  dsimp only []
  by_cases h : Qs / w < lim
  · have h' : Q / w < 2 ^ LTree.ceilLog2 k := hlt_iff.mp h
    simp only [h, h', ↓reduceIte]
    rw [hdiv]
    by_cases hs0 : s = 0
    · rw [hs0]; simp
    · have hQs_ge : cap ≤ Qs := hs_ge (by wr_omega)
      have hqw_ge : 2 ^ s ≤ Q / w := by
        have h1 : 1 ≤ Qs / w := Nat.div_pos (le_trans hw_cap hQs_ge) (by wr_omega)
        rw [hdiv] at h1
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by wr_omega))).mp h1 |> fun hh => by simpa using hh
      exact nat_log_two_div_pow hqw_ge
  · have h' : ¬ Q / w < 2 ^ LTree.ceilLog2 k := mt hlt_iff.mpr h
    simp only [h, h', ↓reduceIte]; rfl

end RefGraftScaledBucketMath

/-! ## Section 2: `refGraftSumLeafWeightScaled` -/

section RefGraftSumScaled

/-- Accumulates `Q = qHi * (2 * cap) + qLo` (`qLo < 2 * cap`) over the `k` components of one leaf
and halves `(qHi, qLo)` until `qHi = 0`, writing `[Q_s, s, lim]` into `pOut3[0..3)` in `O(k + 1)`
time with all intermediates `< 3 * cap + 2 ^ Ck`. -/
wram_def refGraftSumLeafWeightScaled (head, k, cap, P, pLeafNext, pUnitWeight, pOut3) {
  twoCap := cap + cap
  qHi := 0
  qLo := 0
  cur := head
  i := 0
  while i < k {
    w := mem[pUnitWeight + cur]
    qLo := qLo + w
    if qLo < twoCap {
      qHi := qHi
    } else {
      qLo := qLo - twoCap
      qHi := qHi + 1
    }
    cur := mem[pLeafNext + cur]
    i := i + 1
  }
  s := 0
  lim := P
  while 0 < qHi {
    halfHi := qHi / 2
    rem := qHi - (halfHi + halfHi)
    halfLo := qLo / 2
    if rem == 1 {
      qLo := halfLo + cap
    } else {
      qLo := halfLo
    }
    qHi := halfHi
    lim := lim / 2
    s := s + 1
  }
  mem[pOut3 + 0] := qLo
  mem[pOut3 + 1] := s
  mem[pOut3 + 2] := lim
  return 0
}

structure RefGraftSumScaledIn where
  head : ℕ
  k : ℕ
  cap : ℕ
  leafNext : List ℕ
  unitWeight : List ℕ
  out3 : List ℕ

def refGraftSumLeafWeightScaledSpec (ws : ℕ) : Spec RefGraftSumScaledIn where
  pre := fun d args =>
    let Ck := LTree.ceilLog2 d.k
    let P := 2 ^ Ck
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pOut3 : ℕ),
      ⌜args = [d.head, d.k, d.cap, P, pLeafNext, pUnitWeight, pOut3] ∧
        1 ≤ d.k ∧ 1 ≤ d.cap ∧
        d.leafNext.length = d.unitWeight.length ∧
        d.out3.length = 3 ∧
        (∀ cid ∈ refGraftWalkLeaf d.leafNext d.head d.k,
          cid < d.leafNext.length ∧ 1 ≤ d.unitWeight.getD cid 0 ∧
          d.unitWeight.getD cid 0 ≤ d.cap) ∧
        3 * d.cap + P + d.k + 32 < 2 ^ ws⌝ *
      Assn.list pLeafNext d.leafNext *
      Assn.list pUnitWeight d.unitWeight *
      Assn.list pOut3 d.out3
  post := fun d args o =>
    let Ck := LTree.ceilLog2 d.k
    let P := 2 ^ Ck
    let Q := ((refGraftWalkLeaf d.leafNext d.head d.k).map fun cid => d.unitWeight.getD cid 0).sum
    let s := refGraftScaleShift Q d.cap
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pOut3 : ℕ),
      ⌜args = [d.head, d.k, d.cap, P, pLeafNext, pUnitWeight, pOut3] ∧ o = 0⌝ *
      Assn.list pLeafNext d.leafNext *
      Assn.list pUnitWeight d.unitWeight *
      Assn.list pOut3 [Q / 2 ^ s, s, 2 ^ (Ck - s)]

private irreducible_def RefGraftSumAccInv (d : RefGraftSumScaledIn)
    (i cur qHi qLo : ℕ) : Prop :=
  i ≤ d.k ∧
  cur = (refGraftSumWalkModel d.leafNext d.unitWeight d.head i).2 ∧
  qLo < 2 * d.cap ∧
  qHi * (2 * d.cap) + qLo =
    ((refGraftWalkLeaf d.leafNext d.head i).map fun cid => d.unitWeight.getD cid 0).sum ∧
  qHi ≤ i

private irreducible_def RefGraftSumHalveInv (Q cap Ck : ℕ)
    (s qHi qLo lim : ℕ) : Prop :=
  s ≤ refGraftScaleShift Q cap ∧
  qLo < 2 * cap ∧
  qHi * (2 * cap) + qLo = Q / 2 ^ s ∧
  lim = 2 ^ (Ck - s)

private lemma refGraft_walk_sum_le {leafNext unitWeight : List ℕ} {head cap : ℕ} :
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

set_option maxHeartbeats 600000 in
theorem refGraftSumLeafWeightScaled_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftSumLeafWeightScaled) :
    Meets ws prog f ((refGraftSumLeafWeightScaledSpec ws).withCost fun d _ => 170 * d.k + 60) := by
  sep_enter d with hk1 hcap1 hlen houtL hvalid hws
  sep_words
  wr_set Ck := LTree.ceilLog2 d.k
  wr_set P := 2 ^ Ck
  wr_set Q := ((refGraftWalkLeaf d.leafNext d.head d.k).map fun cid => d.unitWeight.getD cid 0).sum
  have hk_le_P : d.k ≤ P := LTree.le_two_pow_ceilLog2 d.k hk1
  have hQ_le_kcap : Q ≤ d.k * d.cap :=
    refGraft_walk_sum_le d.k (fun cid hc => (hvalid cid hc).2.2)
  have hQ_le : Q ≤ P * d.cap := le_trans hQ_le_kcap (Nat.mul_le_mul_right d.cap hk_le_P)
  have hs_props := refGraftScaleShift_props hcap1 hQ_le
  have hCk_le_k : Ck ≤ d.k := by
    have : Ck < 2 ^ Ck := Nat.lt_two_pow_self
    -- More directly: `ceilLog2 k ≤ k` for all `k`
    have hle : ∀ n, LTree.ceilLog2 n ≤ n := fun n => by
      unfold LTree.ceilLog2; split_ifs with h
      · wr_omega
      · have hlt := Nat.log_lt_self 2 (show n - 1 ≠ 0 by wr_omega); wr_omega
    exact hle d.k
  have hs_le_k : refGraftScaleShift Q d.cap ≤ d.k := le_trans hs_props.1 hCk_le_k
  have hpLN_end : 0 < d.leafNext.length → pLeafNext + d.leafNext.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpUW_end : 0 < d.unitWeight.length → pUnitWeight + d.unitWeight.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpO_end : pOut3 + 3 ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega : 0 < d.out3.length)); wr_omega
  have hpO0 : pOut3 + 0 < 2 ^ ws := by wr_omega
  have hpO1 : pOut3 + 1 < 2 ^ ws := by wr_omega
  have hpO2 : pOut3 + 2 < 2 ^ ws := by wr_omega
  sep_step -- twoCap := cap + cap
  have htc : twoCap = d.cap + d.cap := htwoCap; subst htc
  sep_step -- qHi := 0
  sep_step -- qLo := 0
  sep_step -- cur := head
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.head, d.k, d.cap, P, pLeafNext, pUnitWeight, pOut3,
        d.cap + d.cap, st.2.2.1, st.2.2.2.1, st.2.1, st.1, st.2.2.2.2, 0, 0, 0, 0, 0],
      RefGraftSumAccInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      80 * (d.k - st.1) + 90 * d.k + 40,
      [Assn.list pLeafNext d.leafNext, Assn.list pUnitWeight d.unitWeight,
       Assn.list pOut3 d.out3]⟩ : SInv))
    (fun st => d.k - st.1)
    from (0, d.head, 0, 0, 0)
    with ⟨i, cur, qHi, qLo, w0⟩
  · rw [RefGraftSumAccInv_def] at hinv
    obtain ⟨hi_le, hcur_eq, hqLo_lt, hsum_eq, hqHi_le⟩ := hinv
    have hi_lt : i < d.k := by wr_omega
    have hmem_cur : cur ∈ refGraftWalkLeaf d.leafNext d.head d.k := by
      rw [hcur_eq, refGraftSumWalkModel_cur_eq d.leafNext d.unitWeight d.head d.k i hi_lt,
        List.getD_eq_getElem _ _ (by rw [refGraftWalkLeaf_length]; exact hi_lt)]
      exact List.getElem_mem _
    obtain ⟨hcur_lt, hw1, hw_cap⟩ := hvalid cur hmem_cur
    have hpUW_c : pUnitWeight + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pUnitWeight) (hpUW_end (by wr_omega))
    have hpLN_c : pLeafNext + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcur_lt pLeafNext) (hpLN_end (by wr_omega))
    wr_set wVal := d.unitWeight[cur]'(by wr_omega)
    have hw_get : d.unitWeight.getD cur 0 = wVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hw_get] at hw1 hw_cap
    have hsum_succ : ((refGraftWalkLeaf d.leafNext d.head (i + 1)).map fun cid => d.unitWeight.getD cid 0).sum =
        ((refGraftWalkLeaf d.leafNext d.head i).map fun cid => d.unitWeight.getD cid 0).sum + wVal := by
      rw [refGraftWalkLeaf_succ_right d.leafNext d.unitWeight d.head i, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ← hcur_eq, hw_get]
    have hnext_cur : d.leafNext[cur]'hcur_lt = (refGraftSumWalkModel d.leafNext d.unitWeight d.head (i + 1)).2 := by
      dsimp only [refGraftSumWalkModel]; rw [← hcur_eq, List.getD_eq_getElem _ _ hcur_lt]
    sep_step -- w := mem[pUnitWeight + cur]
    have hw1' : w = wVal := hw; subst hw1'
    sep_step -- qLo := qLo + w
    sep_step -- if qLo < twoCap
    · sep_step -- qHi := qHi
      sep_step -- cur := mem[pLeafNext + cur]
      have hinv' : RefGraftSumAccInv d (i + 1) (d.leafNext[cur]'hcur_lt) qHi (qLo + wVal) := by
        rw [RefGraftSumAccInv_def]
        exact ⟨by wr_omega, hnext_cur, by wr_omega, by rw [hsum_succ]; wr_omega, by wr_omega⟩
      sep_step -- i := i + 1
    · sep_step -- seq_assoc
      sep_step -- qLo := qLo - twoCap
      sep_step -- qHi := qHi + 1
      sep_step -- cur := mem[pLeafNext + cur]
      have hinv' : RefGraftSumAccInv d (i + 1) (d.leafNext[cur]'hcur_lt) (qHi + 1) (qLo + wVal - (d.cap + d.cap)) := by
        rw [RefGraftSumAccInv_def]
        exact ⟨by wr_omega, hnext_cur, by wr_omega, by rw [hsum_succ, Nat.add_mul, Nat.one_mul]; wr_omega, by wr_omega⟩
      sep_step -- i := i + 1
  · rw [RefGraftSumAccInv_def] at hinv
    obtain ⟨hi_le, _, hqLo_lt, hsum_eq, hqHi_le⟩ := hinv
    have hi_eq : i = d.k := by wr_omega
    subst i
    sep_step -- s := 0
    sep_step -- lim := P
    sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      (⟨[d.head, d.k, d.cap, P, pLeafNext, pUnitWeight, pOut3,
          d.cap + d.cap, st.2.1, st.2.2.1, cur, d.k, w0,
          st.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
        RefGraftSumHalveInv Q d.cap Ck st.1 st.2.1 st.2.2.1 st.2.2.2.1,
        85 * (refGraftScaleShift Q d.cap - st.1) + 25,
        [Assn.list pLeafNext d.leafNext, Assn.list pUnitWeight d.unitWeight,
         Assn.list pOut3 d.out3]⟩ : SInv))
      (fun st => refGraftScaleShift Q d.cap - st.1)
      from (0, qHi, qLo, P, 0, 0, 0)
      with ⟨s, qHiC, qLoC, limC, halfHi0, rem0, halfLo0⟩
    · rw [RefGraftSumHalveInv_def] at hinv
      obtain ⟨hs_le, hqLoC_lt, hvalC, hlimC⟩ := hinv
      have hs_lt : s < refGraftScaleShift Q d.cap := by
        by_contra hge
        have hseq : s = refGraftScaleShift Q d.cap := by wr_omega
        subst hseq
        have : Q / 2 ^ refGraftScaleShift Q d.cap < 2 * d.cap := hs_props.2.1
        have : 2 * d.cap ≤ qHiC * (2 * d.cap) := Nat.le_mul_of_pos_left _ (by wr_omega)
        wr_omega
      have hqHi_ws : qHiC < 2 ^ ws := by
        have h1 : qHiC * (2 * d.cap) ≤ Q / 2 ^ s := by wr_omega
        have h2 : Q / 2 ^ s ≤ Q := Nat.div_le_self _ _
        have h3 : qHiC ≤ d.k := by
          by_contra hgt; push Not at hgt
          have : (d.k + 1) * (2 * d.cap) ≤ qHiC * (2 * d.cap) := Nat.mul_le_mul_right _ hgt
          wr_nlinarith
        wr_omega
      have hlim_le_P : limC ≤ P := by
        rw [hlimC]; exact Nat.pow_le_pow_right (by wr_omega) (Nat.sub_le Ck s)
      have hlim_half : limC / 2 = 2 ^ (Ck - (s + 1)) := by
        have h1 : s < Ck := lt_of_lt_of_le hs_lt hs_props.1
        rw [hlimC, show Ck - s = (Ck - (s + 1)) + 1 by wr_omega, Nat.pow_succ, Nat.mul_div_cancel _ (by wr_omega)]
      have hdiv_step : (qHiC / 2) * (2 * d.cap) +
          (if qHiC - (qHiC / 2 + qHiC / 2) = 1 then qLoC / 2 + d.cap else qLoC / 2) = Q / 2 ^ (s + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← hvalC]
        by_cases hodd : qHiC - (qHiC / 2 + qHiC / 2) = 1
        · simp only [hodd, ↓reduceIte]
          have hq : qHiC = 2 * (qHiC / 2) + 1 := by wr_omega
          have hl : qLoC = 2 * (qLoC / 2) + qLoC % 2 := (Nat.div_add_mod qLoC 2).symm
          have hmod : qLoC % 2 < 2 := Nat.mod_lt qLoC (by wr_omega)
          have hmul : qHiC * (2 * d.cap) + qLoC =
              2 * ((qHiC / 2) * (2 * d.cap) + (qLoC / 2 + d.cap)) + qLoC % 2 := by
            conv_lhs => rw [hq, hl]
            ring
          rw [hmul, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
        · simp only [hodd, ↓reduceIte]
          have hq : qHiC = 2 * (qHiC / 2) := by wr_omega
          have hl : qLoC = 2 * (qLoC / 2) + qLoC % 2 := (Nat.div_add_mod qLoC 2).symm
          have hmod : qLoC % 2 < 2 := Nat.mod_lt qLoC (by wr_omega)
          have hmul : qHiC * (2 * d.cap) + qLoC =
              2 * ((qHiC / 2) * (2 * d.cap) + qLoC / 2) + qLoC % 2 := by
            conv_lhs => rw [hq, hl]
            ring
          rw [hmul, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
      sep_step -- halfHi := qHi / 2
      sep_step -- rem := qHi - (halfHi + halfHi)
      sep_step -- halfLo := qLo / 2
      sep_step -- if rem == 1
      · have hrem1 : qHiC - (qHiC / 2 + qHiC / 2) = 1 := by wr_omega
        sep_step -- qLo := halfLo + cap
        sep_step -- qHi := halfHi
        sep_step -- lim := lim / 2
        have hinv' : RefGraftSumHalveInv Q d.cap Ck (s + 1) (qHiC / 2) (qLoC / 2 + d.cap) (limC / 2) := by
          rw [RefGraftSumHalveInv_def]
          exact ⟨by wr_omega, by wr_omega, by simpa only [hrem1, ↓reduceIte] using hdiv_step, hlim_half⟩
        sep_step -- s := s + 1
      · have hrem0 : qHiC - (qHiC / 2 + qHiC / 2) ≠ 1 := by wr_omega
        sep_step -- qLo := halfLo
        sep_step -- qHi := halfHi
        sep_step -- lim := lim / 2
        have hinv' : RefGraftSumHalveInv Q d.cap Ck (s + 1) (qHiC / 2) (qLoC / 2) (limC / 2) := by
          rw [RefGraftSumHalveInv_def]
          exact ⟨by wr_omega, by wr_omega, by simpa only [hrem0, ↓reduceIte] using hdiv_step, hlim_half⟩
        sep_step -- s := s + 1
    · rw [RefGraftSumHalveInv_def] at hinv
      obtain ⟨hs_le, hqLoC_lt, hvalC, hlimC⟩ := hinv
      have hqHi0 : qHiC = 0 := by wr_omega
      subst hqHi0
      have hqLo_eq : qLoC = Q / 2 ^ s := by wr_omega
      have hs_eq : s = refGraftScaleShift Q d.cap := by
        by_contra hne
        have hs_lt : s < refGraftScaleShift Q d.cap := by wr_omega
        dsimp only [refGraftScaleShift] at hs_lt
        split_ifs at hs_lt with hlt
        · wr_omega
        · have h1 : 2 ^ s ≤ Q / (2 * d.cap) := le_trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
            (Nat.pow_log_le_self 2 (by
              have : 1 ≤ Q / (2 * d.cap) := Nat.div_pos (by wr_omega) (by wr_omega); wr_omega))
          have h2 : 2 ^ s * (2 * d.cap) ≤ Q := (Nat.le_div_iff_mul_le (by wr_omega)).mp h1
          have h3 : 2 * d.cap ≤ Q / 2 ^ s := (Nat.le_div_iff_mul_le (Nat.pow_pos (by wr_omega))).mpr (by wr_linarith)
          wr_omega
      subst hs_eq; subst hqLo_eq; subst hlimC
      have hlim_ws : 2 ^ (Ck - refGraftScaleShift Q d.cap) < 2 ^ ws := by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by wr_omega) (Nat.sub_le Ck (refGraftScaleShift Q d.cap))
        wr_omega
      sep_step -- mem[pOut3 + 0] := qLo
      sep_step -- mem[pOut3 + 1] := s
      sep_step -- mem[pOut3 + 2] := lim
      have hlist3 : ((d.out3.set 0 (Q / 2 ^ refGraftScaleShift Q d.cap)).set 1 (refGraftScaleShift Q d.cap)).set 2
          (2 ^ (Ck - refGraftScaleShift Q d.cap)) =
          [Q / 2 ^ refGraftScaleShift Q d.cap, refGraftScaleShift Q d.cap,
           2 ^ (Ck - refGraftScaleShift Q d.cap)] := by
        rcases h : d.out3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | rest⟩⟩⟩
        · simp [h] at houtL
        · simp [h] at houtL
        · simp [h] at houtL
        · rfl
        · simp [h] at houtL
      rw [hlist3]
      sep_step -- return 0
    · rw [RefGraftSumHalveInv_def]
      exact ⟨Nat.zero_le _, hqLo_lt, by rw [Nat.pow_zero, Nat.div_one]; exact hsum_eq, by simp [P]⟩
  · rw [RefGraftSumAccInv_def]
    exact ⟨Nat.zero_le _, rfl, by wr_omega, by simp [refGraftWalkLeaf], Nat.zero_le _⟩

end RefGraftSumScaled

/-! ## Section 3: `refGraftBucketCountScaled` -/

section RefGraftBucketScaled

/-- Counts units in each capped bucket `b ∈ {0 .. Ck}` using scaled `(Qs, s, lim)`, producing
the exact same bucket counts as `refGraftBucketCountModel` in `O(k + 1)` time. -/
wram_def refGraftBucketCountScaled
    (head, k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pLogTbl, pBCount) {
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
    cnt := mem[pBCount + b]
    mem[pBCount + b] := cnt + 1
    cur := mem[pLeafNext + cur]
    i := i + 1
  }
  return 0
}

structure RefGraftBucketCountScaledIn where
  head : ℕ
  k : ℕ
  cap : ℕ
  Q : ℕ
  leafNext : List ℕ
  unitWeight : List ℕ
  logTbl : List ℕ
  bCount0 : List ℕ

def refGraftBucketCountScaledSpec (ws : ℕ) : Spec RefGraftBucketCountScaledIn where
  pre := fun d args =>
    let Ck := LTree.ceilLog2 d.k
    let s := refGraftScaleShift d.Q d.cap
    let Qs := d.Q / 2 ^ s
    let lim := 2 ^ (Ck - s)
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pLogTbl : ℕ) (pBCount : ℕ),
      ⌜args = [d.head, d.k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pLogTbl, pBCount] ∧
        1 ≤ d.k ∧ 1 ≤ d.cap ∧
        d.Q ≤ 2 ^ Ck * d.cap ∧
        d.leafNext.length = d.unitWeight.length ∧
        2 ^ Ck ≤ d.logTbl.length ∧
        (∀ q < 2 ^ Ck, d.logTbl.getD q 0 = Nat.log 2 q) ∧
        Ck + 1 ≤ d.bCount0.length ∧
        (∀ b ≤ Ck, d.bCount0.getD b 0 = 0) ∧
        (∀ cid ∈ refGraftWalkLeaf d.leafNext d.head d.k,
          cid < d.leafNext.length ∧ 1 ≤ d.unitWeight.getD cid 0 ∧
          d.unitWeight.getD cid 0 ≤ d.cap) ∧
        2 * d.cap + 2 ^ Ck + d.k + 32 < 2 ^ ws⌝ *
      Assn.list pLeafNext d.leafNext * Assn.list pUnitWeight d.unitWeight *
      Assn.list pLogTbl d.logTbl * Assn.list pBCount d.bCount0
  post := fun d args o =>
    let Ck := LTree.ceilLog2 d.k
    let s := refGraftScaleShift d.Q d.cap
    let Qs := d.Q / 2 ^ s
    let lim := 2 ^ (Ck - s)
    ⨆ (pLeafNext : ℕ) (pUnitWeight : ℕ) (pLogTbl : ℕ) (pBCount : ℕ),
      ⌜args = [d.head, d.k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pLogTbl, pBCount] ∧ o = 0⌝ *
      Assn.list pLeafNext d.leafNext * Assn.list pUnitWeight d.unitWeight *
      Assn.list pLogTbl d.logTbl *
      Assn.list pBCount (refGraftBucketCountModel d.k d.Q d.leafNext d.unitWeight d.head d.bCount0 d.k).2

private irreducible_def RefGraftBucketCountScaledInv (d : RefGraftBucketCountScaledIn)
    (i cur : ℕ) (bcCur : List ℕ) : Prop :=
  i ≤ d.k ∧
  (cur, bcCur) = refGraftBucketCountModel d.k d.Q d.leafNext d.unitWeight d.head d.bCount0 i

set_option maxHeartbeats 600000 in
theorem refGraftBucketCountScaled_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBucketCountScaled) :
    Meets ws prog f ((refGraftBucketCountScaledSpec ws).withCost fun d _ => 110 * d.k + 35) := by
  sep_enter d with hk1 hcap1 hQle hlen hlogL hlogSpec hbcL hbc0 hvalid hws
  sep_words
  wr_set Ck := LTree.ceilLog2 d.k
  wr_set s := refGraftScaleShift d.Q d.cap
  wr_set Qs := d.Q / 2 ^ s
  wr_set lim := 2 ^ (Ck - s)
  obtain ⟨hs_le, hQs_lt, _⟩ := refGraftScaleShift_props hcap1 hQle
  have hlim_le : lim ≤ 2 ^ Ck := Nat.pow_le_pow_right (by wr_omega) (Nat.sub_le Ck s)
  have hP_pos : 0 < 2 ^ Ck := Nat.two_pow_pos Ck
  have hlog_pos : 0 < d.logTbl.length := lt_of_lt_of_le hP_pos hlogL
  have hpLN_end : 0 < d.leafNext.length → pLeafNext + d.leafNext.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpUW_end : 0 < d.unitWeight.length → pUnitWeight + d.unitWeight.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpLog_end : 0 < d.logTbl.length → pLogTbl + d.logTbl.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpBC_end : 0 < d.bCount0.length → pBCount + d.bCount0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  sep_step -- cur := head
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.head, d.k, Qs, s, lim, Ck, pLeafNext, pUnitWeight, pLogTbl, pBCount,
        st.2.1, st.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      RefGraftBucketCountScaledInv d st.1 st.2.1 st.2.2.1,
      110 * (d.k - st.1) + 12,
      [Assn.list pLeafNext d.leafNext, Assn.list pUnitWeight d.unitWeight,
       Assn.list pLogTbl d.logTbl, Assn.list pBCount st.2.2.1]⟩ : SInv))
    (fun st => d.k - st.1)
    from (0, d.head, d.bCount0, 0, 0, 0, 0, 0)
    with ⟨i, cur, bcCur, w0, q0, lb0, b0, cnt0⟩
  · rw [RefGraftBucketCountScaledInv_def] at hinv
    obtain ⟨hi_le, hst_eq⟩ := hinv
    have hi_lt : i < d.k := by wr_omega
    have hcur_node : cur = (refGraftSumWalkModel d.leafNext d.unitWeight d.head i).2 := by
      have h1 : cur = (refGraftBucketCountModel d.k d.Q d.leafNext d.unitWeight d.head d.bCount0 i).1 :=
        congrArg Prod.fst hst_eq
      rw [h1, refGraftBucketCountModel_cur]
    have hbcCur_len : bcCur.length = d.bCount0.length := by
      have h2 : bcCur = (refGraftBucketCountModel d.k d.Q d.leafNext d.unitWeight d.head d.bCount0 i).2 :=
        congrArg Prod.snd hst_eq
      rw [h2, refGraftBucketCountModel_length]
    have hmem_cur : cur ∈ refGraftWalkLeaf d.leafNext d.head d.k := by
      rw [hcur_node, refGraftSumWalkModel_cur_eq d.leafNext d.unitWeight d.head d.k i hi_lt,
        List.getD_eq_getElem _ _ (by rw [refGraftWalkLeaf_length]; exact hi_lt)]
      exact List.getElem_mem _
    obtain ⟨hcur_lt, hw1, hw_cap⟩ := hvalid cur hmem_cur
    wr_set wVal := d.unitWeight[cur]'(by wr_omega)
    have hw_get : d.unitWeight.getD cur 0 = wVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hw_get] at hw1 hw_cap
    have hbucket_eq := refGraftCappedBucket_eq_scaled hk1 hcap1 hw1 hw_cap hQle
    wr_set bVal := refGraftCappedBucket d.k d.Q wVal
    have hbVal_le : bVal ≤ Ck := refGraftCappedBucket_le d.k d.Q wVal
    have hcnt_le_i : bcCur.getD bVal 0 ≤ i := by
      have h2 : bcCur = (refGraftBucketCountModel d.k d.Q d.leafNext d.unitWeight d.head d.bCount0 i).2 :=
        congrArg Prod.snd hst_eq
      rw [h2, refGraftBucketCountModel_spec d.k d.Q d.leafNext d.unitWeight d.bCount0 d.head hbcL hbc0 i (by wr_omega) bVal hbVal_le]
      exact le_trans (List.length_filter_le ..) (by rw [refGraftWalkLeaf_length])
    have hpUW_c : pUnitWeight + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pUnitWeight) (hpUW_end (by wr_omega))
    have hpLN_c : pLeafNext + cur < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcur_lt pLeafNext) (hpLN_end (by wr_omega))
    have hpBC_b : pBCount + bVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pBCount) (hpBC_end (by wr_omega))
    sep_step -- w := mem[pUnitWeight + cur]
    have hw1' : w = wVal := hw; subst hw1'
    sep_step -- q := Qs / w
    sep_step -- if q < lim
    · have hq_lt_lim : Qs / wVal < lim := by wr_omega
      have hq_lt_P : Qs / wVal < 2 ^ Ck := lt_of_lt_of_le hq_lt_lim hlim_le
      have hq_lt_log : Qs / wVal < d.logTbl.length := lt_of_lt_of_le hq_lt_P hlogL
      have hpLog_q : pLogTbl + (Qs / wVal) < 2 ^ ws :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq_lt_log pLogTbl) (hpLog_end hlog_pos)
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
      have hcnt_ws : bcCur[bVal]'(by wr_omega) + 1 < 2 ^ ws := by
        rw [← List.getD_eq_getElem bcCur 0 (by wr_omega)]; wr_omega
      sep_step -- cnt := mem[pBCount + b]
      sep_step -- mem[pBCount + b] := cnt + 1
      sep_step -- cur := mem[pLeafNext + cur]
      have hinv' : RefGraftBucketCountScaledInv d (i + 1) (d.leafNext[cur]'hcur_lt)
          (bcCur.set bVal (bcCur[bVal]'(by wr_omega) + 1)) := by
        rw [RefGraftBucketCountScaledInv_def]; refine ⟨by wr_omega, ?_⟩
        dsimp only [refGraftBucketCountModel]; rw [← hst_eq, hw_get, List.getD_eq_getElem _ _ hcur_lt,
          List.getD_eq_getElem bcCur 0 (by wr_omega)]
      sep_step -- i := i + 1
    · have hq_ge_lim : ¬ Qs / wVal < lim := by wr_omega
      have hb_eq : Ck = bVal := by
        dsimp only [Qs, s, lim, Ck] at hq_ge_lim ⊢
        simpa only [hq_ge_lim, ↓reduceIte] using hbucket_eq
      sep_step -- b := Ck
      rw [hb_eq]
      have hcnt_ws : bcCur[bVal]'(by wr_omega) + 1 < 2 ^ ws := by
        rw [← List.getD_eq_getElem bcCur 0 (by wr_omega)]; wr_omega
      sep_step -- cnt := mem[pBCount + b]
      sep_step -- mem[pBCount + b] := cnt + 1
      sep_step -- cur := mem[pLeafNext + cur]
      have hinv' : RefGraftBucketCountScaledInv d (i + 1) (d.leafNext[cur]'hcur_lt)
          (bcCur.set bVal (bcCur[bVal]'(by wr_omega) + 1)) := by
        rw [RefGraftBucketCountScaledInv_def]; refine ⟨by wr_omega, ?_⟩
        dsimp only [refGraftBucketCountModel]; rw [← hst_eq, hw_get, List.getD_eq_getElem _ _ hcur_lt,
          List.getD_eq_getElem bcCur 0 (by wr_omega)]
      sep_step -- i := i + 1
  · rw [RefGraftBucketCountScaledInv_def] at hinv
    obtain ⟨hi_le, hst_eq⟩ := hinv
    have hi_eq : i = d.k := by wr_omega
    subst i
    have hbc_eq : bcCur = (refGraftBucketCountModel d.k d.Q d.leafNext d.unitWeight d.head d.bCount0 d.k).2 :=
      congrArg Prod.snd hst_eq
    subst hbc_eq
    sep_step -- return 0
  · rw [RefGraftBucketCountScaledInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftBucketScaled

end

end MinorDecomp.Dyn
