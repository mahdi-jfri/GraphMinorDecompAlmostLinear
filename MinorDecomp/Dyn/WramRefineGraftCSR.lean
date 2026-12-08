module

public import MinorDecomp.Dyn.WramRefineGraftExtract2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Phase 1c of Refinement Grafting: CSR Construction & `H - X` BFS Components (`WramRefineGraftCSR`)

Implements and verifies:
* `refGraftCsrCount`, `refGraftCsrPrefix`, `refGraftCsrScatter`, `refGraftBuildCSR`:
  builds CSR `(csrHead[0..N_H+1], csrAdj[0..M_H])` from directed edge list `(hxU, hxV)` in `O(N_H + M_H + 1)`.
* `refGraftRelaxAdj`, `refGraftBfsOneComp`, `refGraftBfsComps`:
  partitions `0 .. numV + nBlk - 1` into connected components of `H - X` in `O(N_H + M_H + 1)`,
  setting `isUnb[cid] = 1` for unblocked components (discovered from `0 .. numV - 1`) and
  `isUnb[cid] = 0`, `blkOfCid[cid] = bIdx` for isolated blockages (`numV + bIdx` unvisited after `0 .. numV - 1`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: CSR Construction (`refGraftBuildCSR`) -/

section RefGraftCSR

/-- Count pass: increments `cnt[hxU[e]]` for `e = 0 .. k - 1`. -/
def refGraftCsrCountModel (hxU : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, cnt => cnt
  | e + 1, cnt =>
    let cur := refGraftCsrCountModel hxU e cnt
    let u := hxU.getD e 0
    cur.set u (cur.getD u 0 + 1)

lemma refGraftCsrCountModel_length (hxU : List ℕ) (e : ℕ) (cnt : List ℕ) :
    (refGraftCsrCountModel hxU e cnt).length = cnt.length := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [refGraftCsrCountModel, List.length_set, ih]

lemma refGraftCsrCountModel_getD (hxU : List ℕ) (N_H k : ℕ) (cnt : List ℕ)
    (hcnt : cnt = List.replicate N_H 0) (hu : ∀ e < k, hxU.getD e 0 < N_H) :
    ∀ u < N_H, (refGraftCsrCountModel hxU k cnt).getD u 0 =
      ((Finset.range k).filter fun e => hxU.getD e 0 = u).card := by
  induction k with
  | zero =>
    intro u huN; subst hcnt
    rw [refGraftCsrCountModel, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact huN),
      List.getElem_replicate]
    simp
  | succ k ih =>
    intro u huN
    have ih' := ih (fun e he => hu e (by wr_omega)) u huN
    simp only [refGraftCsrCountModel]
    wr_set cur := refGraftCsrCountModel hxU k cnt
    have hcur_len : cur.length = N_H := by rw [refGraftCsrCountModel_length, hcnt, List.length_replicate]
    have hk_lt : hxU.getD k 0 < N_H := hu k (by wr_omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases heq : hxU.getD k 0 = u
    · rw [ite_eq_left_iff.mpr fun h => absurd heq h, Finset.card_insert_of_notMem (by simp)]
      rw [heq, List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega), List.getElem_set_self, ih']
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      rw [List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega), List.getElem_set_ne heq,
        ← List.getD_eq_getElem _ _ (by wr_omega), ih']

lemma refGraftCsrCountModel_sum (hxU : List ℕ) (N_H k : ℕ)
    (hu : ∀ e < k, hxU.getD e 0 < N_H) :
    ∑ u ∈ Finset.range N_H, (refGraftCsrCountModel hxU k (List.replicate N_H 0)).getD u 0 = k := by
  have h1 : ∀ u ∈ Finset.range N_H,
      (refGraftCsrCountModel hxU k (List.replicate N_H 0)).getD u 0 =
      ((Finset.range k).filter fun e => hxU.getD e 0 = u).card := fun u hu' =>
    refGraftCsrCountModel_getD hxU N_H k _ rfl hu u (Finset.mem_range.mp hu')
  rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
  · have heq : (Finset.range N_H).biUnion (fun u => (Finset.range k).filter fun e => hxU.getD e 0 = u) =
        Finset.range k := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨hxU.getD e 0, hu e he, he, rfl⟩⟩
    rw [heq, Finset.card_range]
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2

wram_def refGraftCsrCount (pHxU, M_H, pDeg) {
  e := 0
  while e < M_H {
    u := mem[pHxU + e]
    c := mem[pDeg + u]
    mem[pDeg + u] := c + 1
    e := e + 1
  }
  return 0
}

structure RefGraftCsrCountIn where
  N_H : ℕ
  M_H : ℕ
  hxU : List ℕ
  deg : List ℕ

def refGraftCsrCountSpec (ws : ℕ) : Spec RefGraftCsrCountIn where
  pre := fun d args =>
    ⨆ (pHxU : ℕ) (pDeg : ℕ),
      ⌜args = [pHxU, d.M_H, pDeg] ∧
        d.M_H ≤ d.hxU.length ∧ d.deg.length = d.N_H ∧
        (∀ e < d.M_H, d.hxU.getD e 0 < d.N_H) ∧
        (∀ e < d.M_H, (refGraftCsrCountModel d.hxU e d.deg).getD (d.hxU.getD e 0) 0 + 1 < 2 ^ ws) ∧
        d.N_H + d.hxU.length + d.M_H + 32 < 2 ^ ws⌝ *
      Assn.list pHxU d.hxU * Assn.list pDeg d.deg
  post := fun d args o =>
    ⨆ (pHxU : ℕ) (pDeg : ℕ),
      ⌜args = [pHxU, d.M_H, pDeg] ∧ o = 0⌝ *
      Assn.list pHxU d.hxU * Assn.list pDeg (refGraftCsrCountModel d.hxU d.M_H d.deg)

private irreducible_def RefGraftCsrCountInv (d : RefGraftCsrCountIn) (e : ℕ) (degCur : List ℕ) : Prop :=
  e ≤ d.M_H ∧ degCur = refGraftCsrCountModel d.hxU e d.deg

set_option maxHeartbeats 500000 in
theorem refGraftCsrCount_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCsrCount) :
    Meets ws prog f ((refGraftCsrCountSpec ws).withCost fun d _ => 55 * d.M_H + 30) := by
  sep_enter d with hML hdegL huN hcntWs hws
  sep_words
  have hpU_end : 0 < d.hxU.length → pHxU + d.hxU.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpD_end : 0 < d.N_H → pDeg + d.N_H ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- e := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pHxU, d.M_H, pDeg, st.1, st.2.2.1, st.2.2.2],
      RefGraftCsrCountInv d st.1 st.2.1,
      55 * (d.M_H - st.1) + 12,
      [Assn.list pHxU d.hxU, Assn.list pDeg st.2.1]⟩ : SInv))
    (fun st => d.M_H - st.1)
    from (0, d.deg, 0, 0) with ⟨e, degCur, u0, c0⟩
  · rw [RefGraftCsrCountInv_def] at hinv
    rcases hinv with ⟨he_le, hdegCur⟩
    have he_lt : e < d.M_H := by wr_omega
    have hcur_len : degCur.length = d.N_H := by rw [hdegCur, refGraftCsrCountModel_length, hdegL]
    wr_set uVal := d.hxU[e]'(by wr_omega)
    have hu_get : d.hxU.getD e 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hu_lt : uVal < d.N_H := by rw [← hu_get]; exact huN e he_lt
    wr_set cVal := degCur[uVal]'(by wr_omega)
    have hc_get : degCur.getD uVal 0 = cVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hc1_ws : cVal + 1 < 2 ^ ws := by
      have := hcntWs e he_lt; rw [hu_get, ← hdegCur, hc_get] at this; exact this
    have hpU_e : pHxU + e < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
    have hpD_u : pDeg + uVal < 2 ^ ws := by have := hpD_end (by wr_omega); wr_omega
    sep_step -- u := mem[pHxU + e]
    have hu1 : u = uVal := hu; subst hu1
    sep_step -- c := mem[pDeg + u]
    sep_step -- mem[pDeg + u] := c + 1
    have hinv' : RefGraftCsrCountInv d (e + 1) (degCur.set uVal (cVal + 1)) := by
      rw [RefGraftCsrCountInv_def]; dsimp only [refGraftCsrCountModel]
      rw [hu_get, ← hdegCur, hc_get]; exact ⟨by wr_omega, rfl⟩
    sep_step -- e := e + 1
  · rw [RefGraftCsrCountInv_def] at hinv
    rcases hinv with ⟨he_le, hdegCur⟩
    have he_eq : e = d.M_H := by wr_omega
    subst he_eq; subst hdegCur
    sep_step -- return 0
  · rw [RefGraftCsrCountInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Prefix sum pass: `head[0] := 0`, and for `u = 0 .. N_H - 1`, `cur[u] := sum`,
`sum := sum + deg[u]`, `head[u + 1] := sum`. -/
def refGraftCsrPrefixModel (deg : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, s, headL, curL => (s, headL, curL)
  | u + 1, s, headL, curL =>
    let r := refGraftCsrPrefixModel deg u s headL curL
    let s' := r.1 + deg.getD u 0
    (s', r.2.1.set (u + 1) s', r.2.2.set u r.1)

lemma refGraftCsrPrefixModel_props (deg : List ℕ) (u : ℕ) (head0 cur0 : List ℕ) :
    let r := refGraftCsrPrefixModel deg u 0 head0 cur0
    r.1 = ∑ i ∈ Finset.range u, deg.getD i 0 ∧
    r.2.1.length = head0.length ∧ r.2.2.length = cur0.length := by
  induction u with
  | zero => exact ⟨by simp [refGraftCsrPrefixModel], rfl, rfl⟩
  | succ u ih =>
    simp only [refGraftCsrPrefixModel, Finset.sum_range_succ, List.length_set]
    exact ⟨by rw [ih.1], ih.2.1, ih.2.2⟩

lemma refGraftCsrPrefixModel_getD (deg : List ℕ) (N_H : ℕ) (head0 cur0 : List ℕ)
    (hhL : N_H + 1 ≤ head0.length) (hcL : N_H ≤ cur0.length) (hh0 : head0.getD 0 0 = 0) :
    ∀ k ≤ N_H,
      (∀ u ≤ k, (refGraftCsrPrefixModel deg k 0 head0 cur0).2.1.getD u 0 =
        ∑ i ∈ Finset.range u, deg.getD i 0) ∧
      (∀ u < k, (refGraftCsrPrefixModel deg k 0 head0 cur0).2.2.getD u 0 =
        ∑ i ∈ Finset.range u, deg.getD i 0) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun u hu => by
      have hu0 : u = 0 := by wr_omega
      subst hu0; dsimp only [refGraftCsrPrefixModel]; rw [hh0]; simp,
      fun u hu => by wr_omega⟩
  | succ k ih =>
    obtain ⟨ihH, ihC⟩ := ih (by wr_omega)
    have hp := refGraftCsrPrefixModel_props deg k head0 cur0
    simp only [refGraftCsrPrefixModel]
    constructor
    · intro u hu
      by_cases huk : u = k + 1
      · subst huk
        rw [List.getD_eq_getElem _ _ (by simp [hp.2.1]; wr_omega), List.getElem_set_self,
          Finset.sum_range_succ, hp.1]
      · rw [List.getD_eq_getElem _ _ (by simp [hp.2.1]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ _ (by wr_omega)]
        exact ihH u (by wr_omega)
    · intro u hu
      by_cases huk : u = k
      · subst huk
        rw [List.getD_eq_getElem _ _ (by simp [hp.2.2]; wr_omega), List.getElem_set_self, hp.1]
      · rw [List.getD_eq_getElem _ _ (by simp [hp.2.2]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ _ (by wr_omega)]
        exact ihC u (by wr_omega)

wram_def refGraftCsrPrefix (pDeg, N_H, pHead, pCur) {
  mem[pHead + 0] := 0
  s := 0
  u := 0
  while u < N_H {
    mem[pCur + u] := s
    d := mem[pDeg + u]
    s := s + d
    mem[pHead + u + 1] := s
    u := u + 1
  }
  return s
}

structure RefGraftCsrPrefixIn where
  N_H : ℕ
  deg : List ℕ
  head0 : List ℕ
  cur0 : List ℕ

def refGraftCsrPrefixSpec (ws : ℕ) : Spec RefGraftCsrPrefixIn where
  pre := fun d args =>
    ⨆ (pDeg : ℕ) (pHead : ℕ) (pCur : ℕ),
      ⌜args = [pDeg, d.N_H, pHead, pCur] ∧
        d.deg.length = d.N_H ∧ d.head0.length = d.N_H + 1 ∧ d.cur0.length = d.N_H ∧
        (∑ i ∈ Finset.range d.N_H, d.deg.getD i 0) + d.N_H + 32 < 2 ^ ws⌝ *
      Assn.list pDeg d.deg * Assn.list pHead d.head0 * Assn.list pCur d.cur0
  post := fun d args outSum =>
    ⨆ (pDeg : ℕ) (pHead : ℕ) (pCur : ℕ),
      let r := refGraftCsrPrefixModel d.deg d.N_H 0 (d.head0.set 0 0) d.cur0
      ⌜args = [pDeg, d.N_H, pHead, pCur] ∧ outSum = r.1⌝ *
      Assn.list pDeg d.deg * Assn.list pHead r.2.1 * Assn.list pCur r.2.2

private irreducible_def RefGraftCsrPrefixInv (d : RefGraftCsrPrefixIn)
    (u s : ℕ) (headCur curCur : List ℕ) : Prop :=
  let r := refGraftCsrPrefixModel d.deg u 0 (d.head0.set 0 0) d.cur0
  u ≤ d.N_H ∧ s = r.1 ∧ headCur = r.2.1 ∧ curCur = r.2.2

set_option maxHeartbeats 500000 in
theorem refGraftCsrPrefix_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCsrPrefix) :
    Meets ws prog f ((refGraftCsrPrefixSpec ws).withCost fun d _ => 65 * d.N_H + 35) := by
  sep_enter d with hdegL hheadL hcurL hws
  sep_words
  have hpD_end : 0 < d.N_H → pDeg + d.N_H ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpH_end : pHead + (d.N_H + 1) ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < d.N_H → pCur + d.N_H ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pHead + 0] := 0
  sep_step -- s := 0
  sep_step -- u := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[pDeg, d.N_H, pHead, pCur, st.2.1, st.1, st.2.2.2.2],
      RefGraftCsrPrefixInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      65 * (d.N_H - st.1) + 12,
      [Assn.list pDeg d.deg, Assn.list pHead st.2.2.1, Assn.list pCur st.2.2.2.1]⟩ : SInv))
    (fun st => d.N_H - st.1)
    from (0, 0, d.head0.set 0 0, d.cur0, 0) with ⟨u, s, headCur, curCur, d0⟩
  · rw [RefGraftCsrPrefixInv_def] at hinv
    rcases hinv with ⟨hu_le, hs, hheadCur, hcurCur⟩
    have hu_lt : u < d.N_H := by wr_omega
    have hprops := refGraftCsrPrefixModel_props d.deg u (d.head0.set 0 0) d.cur0
    have hhead_len : headCur.length = d.N_H + 1 := by rw [hheadCur, hprops.2.1, List.length_set, hheadL]
    have hcur_len : curCur.length = d.N_H := by rw [hcurCur, hprops.2.2, hcurL]
    wr_set dVal := d.deg[u]'(by wr_omega)
    have hd_get : d.deg.getD u 0 = dVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hs_sum : s + dVal ≤ ∑ i ∈ Finset.range d.N_H, d.deg.getD i 0 := by
      rw [hs, hprops.1, ← hd_get, ← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
    have hpD_u : pDeg + u < 2 ^ ws := by have := hpD_end (by wr_omega); wr_omega
    have hpC_u : pCur + u < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    have hpH_u1 : pHead + u + 1 < 2 ^ ws := by wr_omega
    sep_step -- mem[pCur + u] := s
    sep_step -- d := mem[pDeg + u]
    have hd1 : d_1 = dVal := hd_1; subst hd1
    sep_step -- s := s + d
    sep_step -- mem[pHead + u + 1] := s
    have hinv' : RefGraftCsrPrefixInv d (u + 1) (s + dVal)
        (headCur.set (u + 1) (s + dVal)) (curCur.set u s) := by
      rw [RefGraftCsrPrefixInv_def]; dsimp only [refGraftCsrPrefixModel]
      rw [hd_get, ← hs, ← hheadCur, ← hcurCur]; exact ⟨by wr_omega, rfl, rfl, rfl⟩
    sep_step -- u := u + 1
  · rw [RefGraftCsrPrefixInv_def] at hinv
    rcases hinv with ⟨hu_le, hs, hheadCur, hcurCur⟩
    have hu_eq : u = d.N_H := by wr_omega
    subst hu_eq; subst hs; subst hheadCur; subst hcurCur
    sep_step -- return s
  · rw [RefGraftCsrPrefixInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

/-- Scatter pass: writes `hxV[e]` to `adj[cur[hxU[e]]]` and increments `cur[hxU[e]]`. -/
def refGraftCsrScatterModel (hxU hxV : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, curL, adjL => (curL, adjL)
  | e + 1, curL, adjL =>
    let r := refGraftCsrScatterModel hxU hxV e curL adjL
    let u := hxU.getD e 0
    let v := hxV.getD e 0
    let pos := r.1.getD u 0
    (r.1.set u (pos + 1), r.2.set pos v)

lemma refGraftCsrScatterModel_lengths (hxU hxV : List ℕ) (e : ℕ) (curL adjL : List ℕ) :
    (refGraftCsrScatterModel hxU hxV e curL adjL).1.length = curL.length ∧
    (refGraftCsrScatterModel hxU hxV e curL adjL).2.length = adjL.length := by
  induction e with
  | zero => exact ⟨rfl, rfl⟩
  | succ e ih => exact ⟨by simp [refGraftCsrScatterModel, ih.1], by simp [refGraftCsrScatterModel, ih.2]⟩

lemma refGraftCsrScatterModel_cur_getD (hxU hxV : List ℕ) (N_H k : ℕ) (cur0 adj0 : List ℕ)
    (hcL : cur0.length = N_H) (hu : ∀ e < k, hxU.getD e 0 < N_H) :
    ∀ u < N_H, (refGraftCsrScatterModel hxU hxV k cur0 adj0).1.getD u 0 =
      cur0.getD u 0 + ((Finset.range k).filter fun e => hxU.getD e 0 = u).card := by
  induction k with
  | zero => intro u _; simp [refGraftCsrScatterModel]
  | succ k ih =>
    intro u huN
    have ih' := ih (fun e he => hu e (by wr_omega)) u huN
    simp only [refGraftCsrScatterModel]
    wr_set r := refGraftCsrScatterModel hxU hxV k cur0 adj0
    have hrl : r.1.length = N_H := by rw [(refGraftCsrScatterModel_lengths hxU hxV k cur0 adj0).1, hcL]
    have hk_lt : hxU.getD k 0 < N_H := hu k (by wr_omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases heq : hxU.getD k 0 = u
    · rw [ite_eq_left_iff.mpr fun h => absurd heq h, Finset.card_insert_of_notMem (by simp)]
      rw [heq, List.getD_eq_getElem _ _ (by simp [hrl]; wr_omega), List.getElem_set_self, ih']; wr_omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      rw [List.getD_eq_getElem _ _ (by simp [hrl]; wr_omega), List.getElem_set_ne heq,
        ← List.getD_eq_getElem _ _ (by wr_omega), ih']

wram_def refGraftCsrScatter (pHxU, pHxV, M_H, pCur, pAdj) {
  e := 0
  while e < M_H {
    u := mem[pHxU + e]
    v := mem[pHxV + e]
    pos := mem[pCur + u]
    mem[pAdj + pos] := v
    mem[pCur + u] := pos + 1
    e := e + 1
  }
  return 0
}

structure RefGraftCsrScatterIn where
  N_H : ℕ
  M_H : ℕ
  hxU : List ℕ
  hxV : List ℕ
  cur0 : List ℕ
  adj0 : List ℕ

def refGraftCsrScatterSpec (ws : ℕ) : Spec RefGraftCsrScatterIn where
  pre := fun d args =>
    ⨆ (pHxU : ℕ) (pHxV : ℕ) (pCur : ℕ) (pAdj : ℕ),
      ⌜args = [pHxU, pHxV, d.M_H, pCur, pAdj] ∧
        d.M_H ≤ d.hxU.length ∧ d.M_H ≤ d.hxV.length ∧
        d.cur0.length = d.N_H ∧ d.M_H ≤ d.adj0.length ∧
        (∀ e < d.M_H,
          let u := d.hxU.getD e 0
          u < d.N_H ∧
          (refGraftCsrScatterModel d.hxU d.hxV e d.cur0 d.adj0).1.getD u 0 < d.M_H) ∧
        d.N_H + d.hxU.length + d.hxV.length + d.adj0.length + 32 < 2 ^ ws⌝ *
      Assn.list pHxU d.hxU * Assn.list pHxV d.hxV *
      Assn.list pCur d.cur0 * Assn.list pAdj d.adj0
  post := fun d args o =>
    ⨆ (pHxU : ℕ) (pHxV : ℕ) (pCur : ℕ) (pAdj : ℕ),
      let r := refGraftCsrScatterModel d.hxU d.hxV d.M_H d.cur0 d.adj0
      ⌜args = [pHxU, pHxV, d.M_H, pCur, pAdj] ∧ o = 0⌝ *
      Assn.list pHxU d.hxU * Assn.list pHxV d.hxV *
      Assn.list pCur r.1 * Assn.list pAdj r.2

private irreducible_def RefGraftCsrScatterInv (d : RefGraftCsrScatterIn)
    (e : ℕ) (curCur adjCur : List ℕ) : Prop :=
  let r := refGraftCsrScatterModel d.hxU d.hxV e d.cur0 d.adj0
  e ≤ d.M_H ∧ curCur = r.1 ∧ adjCur = r.2

set_option maxHeartbeats 500000 in
theorem refGraftCsrScatter_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCsrScatter) :
    Meets ws prog f ((refGraftCsrScatterSpec ws).withCost fun d _ => 75 * d.M_H + 30) := by
  sep_enter d with hUL hVL hcurL hadjL hposOk hws
  sep_words
  have hpU_end : 0 < d.hxU.length → pHxU + d.hxU.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpV_end : 0 < d.hxV.length → pHxV + d.hxV.length ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos h); wr_omega
  have hpC_end : 0 < d.N_H → pCur + d.N_H ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpA_end : 0 < d.adj0.length → pAdj + d.adj0.length ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- e := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pHxU, pHxV, d.M_H, pCur, pAdj, st.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftCsrScatterInv d st.1 st.2.1 st.2.2.1,
      75 * (d.M_H - st.1) + 12,
      [Assn.list pHxU d.hxU, Assn.list pHxV d.hxV,
       Assn.list pCur st.2.1, Assn.list pAdj st.2.2.1]⟩ : SInv))
    (fun st => d.M_H - st.1)
    from (0, d.cur0, d.adj0, 0, 0, 0) with ⟨e, curCur, adjCur, u0, v0, pos0⟩
  · rw [RefGraftCsrScatterInv_def] at hinv
    rcases hinv with ⟨he_le, hcurCur, hadjCur⟩
    have he_lt : e < d.M_H := by wr_omega
    have hlens := refGraftCsrScatterModel_lengths d.hxU d.hxV e d.cur0 d.adj0
    have hcur_len : curCur.length = d.N_H := by rw [hcurCur, hlens.1, hcurL]
    have hadj_len : adjCur.length = d.adj0.length := by rw [hadjCur, hlens.2]
    wr_set uVal := d.hxU[e]'(by wr_omega)
    wr_set vVal := d.hxV[e]'(by wr_omega)
    have hu_get : d.hxU.getD e 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_get : d.hxV.getD e 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hu_lt, hpos_lt⟩ := hposOk e he_lt
    have hu_lt' : uVal < d.N_H := by rw [← hu_get]; exact hu_lt
    wr_set posVal := curCur[uVal]'(by wr_omega)
    have hpos_get : curCur.getD uVal 0 = posVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpos_M : posVal < d.M_H := by rw [← hpos_get, hcurCur, ← hu_get]; exact hpos_lt
    have hpU_e : pHxU + e < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
    have hpV_e : pHxV + e < 2 ^ ws := by have := hpV_end (by wr_omega); wr_omega
    have hpC_u : pCur + uVal < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    have hpA_p : pAdj + posVal < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    sep_step -- u := mem[pHxU + e]
    have hu1 : u = uVal := hu; subst hu1
    sep_step -- v := mem[pHxV + e]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- pos := mem[pCur + u]
    sep_step -- mem[pAdj + pos] := v
    sep_step -- mem[pCur + u] := pos + 1
    have hinv' : RefGraftCsrScatterInv d (e + 1) (curCur.set uVal (posVal + 1)) (adjCur.set posVal vVal) := by
      rw [RefGraftCsrScatterInv_def]; dsimp only [refGraftCsrScatterModel]
      rw [hu_get, hv_get, ← hcurCur, ← hadjCur, hpos_get]; exact ⟨by wr_omega, rfl, rfl⟩
    sep_step -- e := e + 1
  · rw [RefGraftCsrScatterInv_def] at hinv
    rcases hinv with ⟨he_le, hcurCur, hadjCur⟩
    have he_eq : e = d.M_H := by wr_omega
    subst he_eq; subst hcurCur; subst hadjCur
    sep_step -- return 0
  · rw [RefGraftCsrScatterInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

/-- Pure CSR build model combining zeroing, counting, prefix sum, and scatter. -/
def refGraftBuildCSRModel (N_H M_H : ℕ) (hxU hxV head0 cur0 adj0 : List ℕ) :
    List ℕ × List ℕ :=
  let deg := refGraftCsrCountModel hxU M_H (List.replicate N_H 0)
  let pref := refGraftCsrPrefixModel deg N_H 0 (head0.set 0 0) cur0
  let scat := refGraftCsrScatterModel hxU hxV M_H pref.2.2 adj0
  (pref.2.1, scat.2)

/-- Exact CSR characterization: for every `u < N_H` and `v`, `v` appears in
`adj[head[u] .. head[u + 1])` iff `(u, v)` appears in `(hxU, hxV)[0..M_H)`. -/
theorem refGraftBuildCSRModel_spec (N_H M_H : ℕ) (hxU hxV head0 cur0 adj0 : List ℕ)
    (hhL : head0.length = N_H + 1) (hcL : cur0.length = N_H) (haL : M_H ≤ adj0.length)
    (hu : ∀ e < M_H, hxU.getD e 0 < N_H) :
    let res := refGraftBuildCSRModel N_H M_H hxU hxV head0 cur0 adj0
    res.1.length = N_H + 1 ∧ res.2.length = adj0.length ∧
    res.1.getD 0 0 = 0 ∧ res.1.getD N_H 0 = M_H ∧
    (∀ u < N_H, res.1.getD u 0 ≤ res.1.getD (u + 1) 0) ∧
    (∀ u < N_H, ∀ v,
      (∃ pos, res.1.getD u 0 ≤ pos ∧ pos < res.1.getD (u + 1) 0 ∧ res.2.getD pos 0 = v) ↔
      ∃ e < M_H, hxU.getD e 0 = u ∧ hxV.getD e 0 = v) := by
  dsimp only [refGraftBuildCSRModel]
  wr_set deg := refGraftCsrCountModel hxU M_H (List.replicate N_H 0)
  wr_set pref := refGraftCsrPrefixModel deg N_H 0 (head0.set 0 0) cur0
  wr_set scat := refGraftCsrScatterModel hxU hxV M_H pref.2.2 adj0
  have hdeg_len : deg.length = N_H := by simp [deg, refGraftCsrCountModel_length]
  have hpref_props := refGraftCsrPrefixModel_props deg N_H (head0.set 0 0) cur0
  have hh0_get : (head0.set 0 0).getD 0 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hhL]; wr_omega), List.getElem_set_self]
  have hpref_get := refGraftCsrPrefixModel_getD deg N_H (head0.set 0 0) cur0
    (by rw [List.length_set, hhL]) (by wr_omega) hh0_get N_H le_rfl
  have hscat_lens := refGraftCsrScatterModel_lengths hxU hxV M_H pref.2.2 adj0
  have hhead_get : ∀ u ≤ N_H, pref.2.1.getD u 0 = ∑ i ∈ Finset.range u, deg.getD i 0 := hpref_get.1
  have hcur0_get : ∀ u < N_H, pref.2.2.getD u 0 = ∑ i ∈ Finset.range u, deg.getD i 0 := hpref_get.2
  have hhead_N : pref.2.1.getD N_H 0 = M_H := by
    rw [hhead_get N_H le_rfl]; exact refGraftCsrCountModel_sum hxU N_H M_H hu
  have hmono : ∀ u < N_H, pref.2.1.getD u 0 ≤ pref.2.1.getD (u + 1) 0 := fun u huN => by
    rw [hhead_get u (by wr_omega), hhead_get (u + 1) (by wr_omega), Finset.sum_range_succ]; wr_omega
  refine ⟨by rw [hpref_props.2.1, List.length_set, hhL], by rw [hscat_lens.2],
    by rw [hhead_get 0 (Nat.zero_le _)]; simp, hhead_N, hmono, ?_⟩
  -- Prove exact scatter correspondence by induction on `k ≤ M_H`:
  have hscat_ind : ∀ k ≤ M_H,
      (∀ u < N_H, ∀ pos,
        pref.2.1.getD u 0 ≤ pos →
        pos < pref.2.1.getD u 0 + ((Finset.range k).filter fun e => hxU.getD e 0 = u).card →
        ∃ e < k, hxU.getD e 0 = u ∧ (refGraftCsrScatterModel hxU hxV k pref.2.2 adj0).2.getD pos 0 = hxV.getD e 0) ∧
      (∀ e < k, ∃ pos,
        pref.2.1.getD (hxU.getD e 0) 0 ≤ pos ∧
        pos < pref.2.1.getD (hxU.getD e 0) 0 + ((Finset.range k).filter fun i => hxU.getD i 0 = hxU.getD e 0).card ∧
        (refGraftCsrScatterModel hxU hxV k pref.2.2 adj0).2.getD pos 0 = hxV.getD e 0) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ _ _ h1 h2 => by
        simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero] at h2; wr_omega,
        fun _ he => by wr_omega⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by wr_omega)
      wr_set r := refGraftCsrScatterModel hxU hxV k pref.2.2 adj0
      wr_set uk := hxU.getD k 0
      wr_set vk := hxV.getD k 0
      have huk_lt : uk < N_H := hu k (by wr_omega)
      have hcur_k : r.1.getD uk 0 =
          pref.2.1.getD uk 0 + ((Finset.range k).filter fun e => hxU.getD e 0 = uk).card := by
        rw [refGraftCsrScatterModel_cur_getD hxU hxV N_H k pref.2.2 adj0 (by rw [hpref_props.2.2, hcL])
          (fun e he => hu e (by wr_omega)) uk huk_lt, hcur0_get uk huk_lt, hhead_get uk (by wr_omega)]
      have hdeg_uk : deg.getD uk 0 = ((Finset.range M_H).filter fun e => hxU.getD e 0 = uk).card :=
        refGraftCsrCountModel_getD hxU N_H M_H _ rfl hu uk huk_lt
      have hcnt_lt : ((Finset.range k).filter fun e => hxU.getD e 0 = uk).card < deg.getD uk 0 := by
        rw [hdeg_uk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
        · exact Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))
        · have hk_mem : k ∈ (Finset.range M_H).filter (fun e => hxU.getD e 0 = uk) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), rfl⟩
          rw [← heq] at hk_mem; exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1) (by wr_omega)
      have hpos_lt_next : r.1.getD uk 0 < pref.2.1.getD (uk + 1) 0 := by
        rw [hcur_k, hhead_get (uk + 1) (by wr_omega), Finset.sum_range_succ, ← hhead_get uk (by wr_omega)]; wr_omega
      have hpos_lt_M : r.1.getD uk 0 < M_H := by
        have hle : pref.2.1.getD (uk + 1) 0 ≤ pref.2.1.getD N_H 0 := by
          rw [hhead_get (uk + 1) (by wr_omega), hhead_get N_H le_rfl]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
        wr_omega
      have hr2_len : r.2.length = adj0.length := (refGraftCsrScatterModel_lengths hxU hxV k pref.2.2 adj0).2
      have hpos_not_in_other : ∀ u < N_H, u ≠ uk →
          ¬ (pref.2.1.getD u 0 ≤ r.1.getD uk 0 ∧ r.1.getD uk 0 < pref.2.1.getD (u + 1) 0) := by
        intro u huN hne ⟨hlo, hhi⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : pref.2.1.getD (u + 1) 0 ≤ pref.2.1.getD uk 0 := by
            rw [hhead_get (u + 1) (by wr_omega), hhead_get uk (by wr_omega)]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
          wr_omega
        · have : pref.2.1.getD (uk + 1) 0 ≤ pref.2.1.getD u 0 := by
            rw [hhead_get (uk + 1) (by wr_omega), hhead_get u (by wr_omega)]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
          wr_omega
      constructor
      · intro u huN pos hlo hhi
        simp only [refGraftCsrScatterModel]
        by_cases hpu : pos = r.1.getD uk 0
        · subst hpu
          have hueq : u = uk := by
            by_contra hne
            have hle_deg : ((Finset.range (k + 1)).filter fun e => hxU.getD e 0 = u).card ≤ deg.getD u 0 := by
              rw [refGraftCsrCountModel_getD hxU N_H M_H _ rfl hu u huN]
              exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))
            have hhi' : r.1.getD uk 0 < pref.2.1.getD (u + 1) 0 := by
              rw [hhead_get (u + 1) (by wr_omega), Finset.sum_range_succ, ← hhead_get u (by wr_omega)]; wr_omega
            exact hpos_not_in_other u huN hne ⟨hlo, hhi'⟩
          subst hueq
          refine ⟨k, by wr_omega, rfl, ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_len]; wr_omega), List.getElem_set_self]
        · have hhi_prev : pos < pref.2.1.getD u 0 + ((Finset.range k).filter fun e => hxU.getD e 0 = u).card := by
            rw [Finset.range_add_one, Finset.filter_insert] at hhi
            by_cases heq : uk = u
            · rw [ite_eq_left_iff.mpr fun h => absurd heq h, Finset.card_insert_of_notMem (by simp)] at hhi
              rw [heq] at hpu hcur_k; wr_omega
            · rw [ite_eq_right_iff.mpr fun h => absurd h heq] at hhi; exact hhi
          obtain ⟨e, hek, heu, hev⟩ := ih1 u huN pos hlo hhi_prev
          have hpos_lt_adj : pos < adj0.length := by
            have hle_deg : ((Finset.range k).filter fun i => hxU.getD i 0 = u).card ≤ deg.getD u 0 := by
              rw [refGraftCsrCountModel_getD hxU N_H M_H _ rfl hu u huN]
              exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))
            have h1 : pref.2.1.getD (u + 1) 0 ≤ pref.2.1.getD N_H 0 := by
              rw [hhead_get (u + 1) (by wr_omega), hhead_get N_H le_rfl]
              exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
            have h2 : pref.2.1.getD (u + 1) 0 = pref.2.1.getD u 0 + deg.getD u 0 := by
              rw [hhead_get (u + 1) (by wr_omega), Finset.sum_range_succ, ← hhead_get u (by wr_omega)]
            wr_omega
          refine ⟨e, by wr_omega, heu, ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_len]; wr_omega), List.getElem_set_ne (Ne.symm hpu),
            ← List.getD_eq_getElem _ _ (by rw [hr2_len]; wr_omega), hev]
      · intro e he
        simp only [refGraftCsrScatterModel]
        by_cases hek : e = k
        · subst hek
          have hcur_e : r.1.getD uk 0 =
              pref.2.1.getD (hxU.getD e 0) 0 + ((Finset.range e).filter fun i => hxU.getD i 0 = hxU.getD e 0).card := hcur_k
          refine ⟨r.1.getD uk 0, by wr_omega, ?_, ?_⟩
          · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left_iff.mpr fun h => absurd rfl h,
              Finset.card_insert_of_notMem (by simp)]; wr_omega
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_len]; wr_omega), List.getElem_set_self]
        · obtain ⟨pos, hlo, hhi, hval⟩ := ih2 e (by wr_omega)
          have hpos_ne : pos ≠ r.1.getD uk 0 := by
            intro heq; subst heq
            by_cases hueq : hxU.getD e 0 = uk
            · rw [hueq] at hhi; wr_omega
            · have hle_deg : ((Finset.range k).filter fun i => hxU.getD i 0 = hxU.getD e 0).card ≤
                  deg.getD (hxU.getD e 0) 0 := by
                rw [refGraftCsrCountModel_getD hxU N_H M_H _ rfl hu _ (hu e (by wr_omega))]
                exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))
              have hhi' : r.1.getD uk 0 < pref.2.1.getD (hxU.getD e 0 + 1) 0 := by
                rw [hhead_get (hxU.getD e 0 + 1) (by have := hu e (by wr_omega); wr_omega),
                  Finset.sum_range_succ, ← hhead_get (hxU.getD e 0) (by have := hu e (by wr_omega); wr_omega)]; wr_omega
              exact hpos_not_in_other (hxU.getD e 0) (hu e (by wr_omega)) hueq ⟨hlo, hhi'⟩
          refine ⟨pos, hlo, ?_, ?_⟩
          · have hmono_c : ((Finset.range k).filter fun i => hxU.getD i 0 = hxU.getD e 0).card ≤
                ((Finset.range (k + 1)).filter fun i => hxU.getD i 0 = hxU.getD e 0).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))
            wr_omega
          · have hpos_lt_adj : pos < adj0.length := by
              have hle_deg : ((Finset.range k).filter fun i => hxU.getD i 0 = hxU.getD e 0).card ≤
                  deg.getD (hxU.getD e 0) 0 := by
                rw [refGraftCsrCountModel_getD hxU N_H M_H _ rfl hu _ (hu e (by wr_omega))]
                exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))
              have h1 : pref.2.1.getD (hxU.getD e 0 + 1) 0 ≤ pref.2.1.getD N_H 0 := by
                rw [hhead_get (hxU.getD e 0 + 1) (by have := hu e (by wr_omega); wr_omega), hhead_get N_H le_rfl]
                exact Finset.sum_le_sum_of_subset (Finset.range_mono (by have := hu e (by wr_omega); wr_omega))
              have h2 : pref.2.1.getD (hxU.getD e 0 + 1) 0 =
                  pref.2.1.getD (hxU.getD e 0) 0 + deg.getD (hxU.getD e 0) 0 := by
                rw [hhead_get (hxU.getD e 0 + 1) (by have := hu e (by wr_omega); wr_omega),
                  Finset.sum_range_succ, ← hhead_get (hxU.getD e 0) (by have := hu e (by wr_omega); wr_omega)]
              wr_omega
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_len]; wr_omega), List.getElem_set_ne (Ne.symm hpos_ne),
              ← List.getD_eq_getElem _ _ (by rw [hr2_len]; wr_omega), hval]
  obtain ⟨h1, h2⟩ := hscat_ind M_H le_rfl
  intro u huN v
  have hnext : pref.2.1.getD (u + 1) 0 =
      pref.2.1.getD u 0 + ((Finset.range M_H).filter fun e => hxU.getD e 0 = u).card := by
    rw [hhead_get (u + 1) (by wr_omega), Finset.sum_range_succ, ← hhead_get u (by wr_omega),
      refGraftCsrCountModel_getD hxU N_H M_H _ rfl hu u huN]
  constructor
  · rintro ⟨pos, hlo, hhi, hv⟩
    rw [hnext] at hhi
    obtain ⟨e, heM, heu, hev⟩ := h1 u huN pos hlo hhi
    exact ⟨e, heM, heu, by rw [← hev, hv]⟩
  · rintro ⟨e, heM, heu, hev⟩
    obtain ⟨pos, hlo, hhi, hval⟩ := h2 e heM
    rw [heu] at hlo hhi
    exact ⟨pos, hlo, by rw [hnext]; exact hhi, by rw [hval, hev]⟩

wram_def refGraftBuildCSR (fillP countP prefP scatP : ℕ)
    (N_H, M_H, pHxU, pHxV, pDeg, pHead, pCur, pAdj) {
  _r0 := fillP(pDeg, N_H, 0)
  _r1 := countP(pHxU, M_H, pDeg)
  _r2 := prefP(pDeg, N_H, pHead, pCur)
  _r3 := scatP(pHxU, pHxV, M_H, pCur, pAdj)
  return 0
}

structure RefGraftBuildCSRIn where
  N_H : ℕ
  M_H : ℕ
  hxU : List ℕ
  hxV : List ℕ
  deg0 : List ℕ
  head0 : List ℕ
  cur0 : List ℕ
  adj0 : List ℕ

def refGraftBuildCSRSpec (ws : ℕ) : Spec RefGraftBuildCSRIn where
  pre := fun d args =>
    ⨆ (pHxU : ℕ) (pHxV : ℕ) (pDeg : ℕ) (pHead : ℕ) (pCur : ℕ) (pAdj : ℕ),
      ⌜args = [d.N_H, d.M_H, pHxU, pHxV, pDeg, pHead, pCur, pAdj] ∧
        d.M_H ≤ d.hxU.length ∧ d.M_H ≤ d.hxV.length ∧
        d.deg0.length = d.N_H ∧ d.head0.length = d.N_H + 1 ∧
        d.cur0.length = d.N_H ∧ d.M_H ≤ d.adj0.length ∧
        (∀ e < d.M_H, d.hxU.getD e 0 < d.N_H) ∧
        d.N_H + d.hxU.length + d.hxV.length + d.adj0.length + d.M_H + 64 < 2 ^ ws⌝ *
      Assn.list pHxU d.hxU * Assn.list pHxV d.hxV * Assn.list pDeg d.deg0 *
      Assn.list pHead d.head0 * Assn.list pCur d.cur0 * Assn.list pAdj d.adj0
  post := fun d args o =>
    ⨆ (pHxU : ℕ) (pHxV : ℕ) (pDeg : ℕ) (pHead : ℕ) (pCur : ℕ) (pAdj : ℕ)
      (degF : List ℕ) (curF : List ℕ),
      let res := refGraftBuildCSRModel d.N_H d.M_H d.hxU d.hxV d.head0 d.cur0 d.adj0
      ⌜args = [d.N_H, d.M_H, pHxU, pHxV, pDeg, pHead, pCur, pAdj] ∧ o = 0 ∧
        degF.length = d.N_H ∧ curF.length = d.N_H⌝ *
      Assn.list pHxU d.hxU * Assn.list pHxV d.hxV * Assn.list pDeg degF *
      Assn.list pHead res.1 * Assn.list pCur curF * Assn.list pAdj res.2

set_option maxHeartbeats 600000 in
theorem refGraftBuildCSR_meets {ws : ℕ} {prog : Program} {f fillP countP prefP scatP : ℕ}
    {Kfill : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildCSR fillP countP prefP scatP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1)))
    (hcnt : Meets ws prog countP ((refGraftCsrCountSpec ws).withCost fun d _ => 55 * d.M_H + 30))
    (hpref : Meets ws prog prefP ((refGraftCsrPrefixSpec ws).withCost fun d _ => 65 * d.N_H + 35))
    (hscat : Meets ws prog scatP ((refGraftCsrScatterSpec ws).withCost fun d _ => 75 * d.M_H + 30)) :
    Meets ws prog f ((refGraftBuildCSRSpec ws).withCost fun d _ =>
      (Kfill + 65) * d.N_H + 130 * d.M_H + Kfill + 200) := by
  sep_enter d with hUL hVL hdegL hheadL hcurL hadjL huN hws
  sep_words
  wr_set deg := refGraftCsrCountModel d.hxU d.M_H (List.replicate d.N_H 0)
  wr_set pref := refGraftCsrPrefixModel deg d.N_H 0 (d.head0.set 0 0) d.cur0
  wr_set scat := refGraftCsrScatterModel d.hxU d.hxV d.M_H pref.2.2 d.adj0
  have hdeg_len : deg.length = d.N_H := by simp [deg, refGraftCsrCountModel_length]
  have hdeg_sum : ∑ i ∈ Finset.range d.N_H, deg.getD i 0 = d.M_H :=
    refGraftCsrCountModel_sum d.hxU d.N_H d.M_H huN
  have hpref_props := refGraftCsrPrefixModel_props deg d.N_H (d.head0.set 0 0) d.cur0
  have hh0_get : (d.head0.set 0 0).getD 0 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hheadL]; wr_omega), List.getElem_set_self]
  have hpref_get := refGraftCsrPrefixModel_getD deg d.N_H (d.head0.set 0 0) d.cur0
    (by rw [List.length_set, hheadL]) (by wr_omega) hh0_get d.N_H le_rfl
  have hscat_lens := refGraftCsrScatterModel_lengths d.hxU d.hxV d.M_H pref.2.2 d.adj0
  have hcnt_ws : ∀ e < d.M_H,
      (refGraftCsrCountModel d.hxU e (List.replicate d.N_H 0)).getD (d.hxU.getD e 0) 0 + 1 < 2 ^ ws := fun e he => by
    rw [refGraftCsrCountModel_getD d.hxU d.N_H e _ rfl (fun i hi => huN i (by wr_omega)) _ (huN e he)]
    have : ((Finset.range e).filter fun i => d.hxU.getD i 0 = d.hxU.getD e 0).card ≤ e := by
      calc _ ≤ (Finset.range e).card := Finset.card_filter_le ..
        _ = e := Finset.card_range e
    wr_omega
  have hscat_ok : ∀ e < d.M_H,
      let u := d.hxU.getD e 0
      u < d.N_H ∧
      (refGraftCsrScatterModel d.hxU d.hxV e pref.2.2 d.adj0).1.getD u 0 < d.M_H := fun e he => by
    have hu_lt := huN e he
    refine ⟨hu_lt, ?_⟩
    rw [refGraftCsrScatterModel_cur_getD d.hxU d.hxV d.N_H e pref.2.2 d.adj0
      (by rw [hpref_props.2.2, hcurL]) (fun i hi => huN i (by wr_omega)) _ hu_lt,
      hpref_get.2 _ hu_lt]
    have hdeg_u := refGraftCsrCountModel_getD d.hxU d.N_H d.M_H _ rfl huN _ hu_lt
    have hlt_u : ((Finset.range e).filter fun i => d.hxU.getD i 0 = d.hxU.getD e 0).card < deg.getD (d.hxU.getD e 0) 0 := by
      rw [hdeg_u]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)), fun heq => ?_⟩)
      have hm : e ∈ (Finset.range d.M_H).filter (fun i => d.hxU.getD i 0 = d.hxU.getD e 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, rfl⟩
      rw [← heq] at hm; exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) (by wr_omega)
    have hsum_le : (∑ i ∈ Finset.range (d.hxU.getD e 0 + 1), deg.getD i 0) ≤ d.M_H := by
      rw [← hdeg_sum]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
    rw [Finset.sum_range_succ] at hsum_le; wr_omega
  have hpref_cur_len : pref.2.2.length = d.N_H := by rw [hpref_props.2.2, hcurL]
  sep_step from ((d.deg0, 0))
  sep_step from (RefGraftCsrCountIn.mk d.N_H d.M_H d.hxU (List.replicate d.N_H 0))
  sep_step from (RefGraftCsrPrefixIn.mk d.N_H deg d.head0 d.cur0)
  sep_step from (RefGraftCsrScatterIn.mk d.N_H d.M_H d.hxU d.hxV pref.2.2 d.adj0)
  have hcurF_len : scat.1.length = d.N_H := by rw [hscat_lens.1, hpref_props.2.2, hcurL]
  have hmul1 : Kfill * (d.deg0.length + 1) = Kfill * d.N_H + Kfill := by rw [hdegL]; ring
  have hmul2 : (Kfill + 65) * d.N_H = Kfill * d.N_H + 65 * d.N_H := by ring
  sep_step -- return 0

end RefGraftCSR

/-! ## Section 2: BFS Connected Components on CSR (`refGraftBfsComps`) -/

section RefGraftBfsComps

/-- Degree-plus-one weight of vertex `u` in CSR `headL`. -/
def refGraftDegP1 (headL : List ℕ) (u : ℕ) : ℕ :=
  headL.getD (u + 1) 0 - headL.getD u 0 + 1

/-- Unvisited potential: sum of `deg(u) + 1` over all `u < N_H` with `compId[u] = N_H`. -/
def refGraftUnvisPot (headL compId : List ℕ) (N_H : ℕ) : ℕ :=
  ∑ u ∈ (Finset.range N_H).filter (fun u => compId.getD u N_H = N_H), refGraftDegP1 headL u

lemma refGraftUnvisPot_init (headL : List ℕ) (N_H M_H : ℕ)
    (hh0 : headL.getD 0 0 = 0) (hhN : headL.getD N_H 0 = M_H)
    (hmono : ∀ u < N_H, headL.getD u 0 ≤ headL.getD (u + 1) 0) :
    refGraftUnvisPot headL (List.replicate N_H N_H) N_H = M_H + N_H := by
  unfold refGraftUnvisPot refGraftDegP1
  have hfilt : (Finset.range N_H).filter (fun u => (List.replicate N_H N_H).getD u N_H = N_H) =
      Finset.range N_H := by
    ext u; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hu; rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate]
  rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  suffices h : ∀ k ≤ N_H, ∑ u ∈ Finset.range k, (headL.getD (u + 1) 0 - headL.getD u 0) = headL.getD k 0 by
    rw [h N_H le_rfl, hhN]
  intro k hk
  induction k with
  | zero => rw [Finset.range_zero, Finset.sum_empty, hh0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by wr_omega)]
    have := hmono k (by wr_omega); wr_omega

lemma refGraftUnvisPot_set_visited (headL compId : List ℕ) (N_H w cid : ℕ)
    (hcL : compId.length = N_H) (hw : w < N_H) (hunvis : compId.getD w N_H = N_H) (hcid : cid < N_H) :
    refGraftUnvisPot headL (compId.set w cid) N_H + refGraftDegP1 headL w =
      refGraftUnvisPot headL compId N_H := by
  unfold refGraftUnvisPot
  wr_set S := (Finset.range N_H).filter (fun u => compId.getD u N_H = N_H)
  wr_set S' := (Finset.range N_H).filter (fun u => (compId.set w cid).getD u N_H = N_H)
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hunvis⟩
  have hS_eq : S = insert w S' := by
    ext u; simp only [S, S', Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨huN, huU⟩
      by_cases huw : u = w
      · exact Or.inl huw
      · right; refine ⟨huN, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_ne (Ne.symm huw),
          ← List.getD_eq_getElem _ _ (by wr_omega)]; exact huU
    · rintro (rfl | ⟨huN, huU⟩)
      · exact ⟨hw, hunvis⟩
      · have huw : u ≠ w := by
          intro heq; subst heq
          rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self] at huU; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_ne (Ne.symm huw),
          ← List.getD_eq_getElem _ _ (by wr_omega)] at huU
        exact ⟨huN, huU⟩
  have hwNotS' : w ∉ S' := by
    simp only [S', Finset.mem_filter, Finset.mem_range, not_and]
    intro _ h; rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self] at h; wr_omega
  rw [hS_eq, Finset.sum_insert hwNotS']; wr_omega

/-- Relax neighbors `adj[lo + j]` (`j = 0 .. k - 1`) during BFS. -/
def refGraftRelaxAdjModel (adjL : List ℕ) (lo N_H cid : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, tail, compId, qL => (tail, compId, qL)
  | j + 1, tail, compId, qL =>
    let r := refGraftRelaxAdjModel adjL lo N_H cid j tail compId qL
    let w := adjL.getD (lo + j) 0
    if r.2.1.getD w N_H = N_H then
      (r.1 + 1, r.2.1.set w cid, r.2.2.set r.1 w)
    else r

/-- Number of unvisited vertices `u < N_H` (`compId[u] = N_H`). -/
def refGraftUnvisCard (compId : List ℕ) (N_H : ℕ) : ℕ :=
  ((Finset.range N_H).filter fun u => compId.getD u N_H = N_H).card

lemma refGraftUnvisCard_set_visited (compId : List ℕ) (N_H w cid : ℕ)
    (hcL : compId.length = N_H) (hw : w < N_H) (hunvis : compId.getD w N_H = N_H) (hcid : cid < N_H) :
    refGraftUnvisCard (compId.set w cid) N_H + 1 = refGraftUnvisCard compId N_H := by
  unfold refGraftUnvisCard
  wr_set S := (Finset.range N_H).filter (fun u => compId.getD u N_H = N_H)
  wr_set S' := (Finset.range N_H).filter (fun u => (compId.set w cid).getD u N_H = N_H)
  have hS_eq : S = insert w S' := by
    ext u; simp only [S, S', Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨huN, huU⟩
      by_cases huw : u = w
      · exact Or.inl huw
      · right; refine ⟨huN, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_ne (Ne.symm huw),
          ← List.getD_eq_getElem _ _ (by wr_omega)]; exact huU
    · rintro (rfl | ⟨huN, huU⟩)
      · exact ⟨hw, hunvis⟩
      · have huw : u ≠ w := by
          intro heq; subst heq
          rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self] at huU; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_ne (Ne.symm huw),
          ← List.getD_eq_getElem _ _ (by wr_omega)] at huU
        exact ⟨huN, huU⟩
  have hwNotS' : w ∉ S' := by
    simp only [S', Finset.mem_filter, Finset.mem_range, not_and]
    intro _ h; rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self] at h; wr_omega
  rw [hS_eq, Finset.card_insert_of_notMem hwNotS']

lemma refGraftRelaxAdjModel_props (headL adjL : List ℕ) (lo N_H cid k : ℕ)
    (hcid : cid < N_H) (hadj : ∀ j < k, adjL.getD (lo + j) 0 < N_H)
    (tail0 : ℕ) (comp0 q0 : List ℕ) (hcL : comp0.length = N_H)
    (hqCap : tail0 + refGraftUnvisCard comp0 N_H ≤ q0.length) :
    let r := refGraftRelaxAdjModel adjL lo N_H cid k tail0 comp0 q0
    tail0 ≤ r.1 ∧ r.2.1.length = N_H ∧ r.2.2.length = q0.length ∧
    r.1 + refGraftUnvisCard r.2.1 N_H = tail0 + refGraftUnvisCard comp0 N_H ∧
    (∀ i < tail0, r.2.2.getD i 0 = q0.getD i 0) ∧
    (∀ u < N_H, comp0.getD u N_H ≠ N_H → r.2.1.getD u N_H = comp0.getD u N_H) ∧
    (∀ u < N_H, comp0.getD u N_H = N_H → r.2.1.getD u N_H = N_H ∨ r.2.1.getD u N_H = cid) ∧
    (∀ j < k, r.2.1.getD (adjL.getD (lo + j) 0) N_H ≠ N_H) ∧
    (∀ i, tail0 ≤ i → i < r.1 → r.2.2.getD i 0 < N_H ∧ r.2.1.getD (r.2.2.getD i 0) N_H = cid) ∧
    refGraftUnvisPot headL r.2.1 N_H +
      (∑ i ∈ Finset.Ico tail0 r.1, refGraftDegP1 headL (r.2.2.getD i 0)) =
      refGraftUnvisPot headL comp0 N_H := by
  induction k with
  | zero =>
    dsimp only [refGraftRelaxAdjModel]
    exact ⟨le_rfl, hcL, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => Or.inl h,
      fun _ h => by wr_omega, fun _ h1 h2 => by wr_omega, by simp⟩
  | succ k ih =>
    have ih' := ih (fun j hj => hadj j (by wr_omega))
    simp only [refGraftRelaxAdjModel]
    wr_set r := refGraftRelaxAdjModel adjL lo N_H cid k tail0 comp0 q0
    wr_set w := adjL.getD (lo + k) 0
    have hw_lt : w < N_H := hadj k (by wr_omega)
    rcases ih' with ⟨ht_le, hr1_len, hr2_len, hcard_eq, hq_old, hcomp_old, hcomp_new, hvis_k, hq_new, hpot⟩
    by_cases hwU : r.2.1.getD w N_H = N_H
    · rw [ite_eq_left_iff.mpr fun h => absurd hwU h]
      have hpot_w := refGraftUnvisPot_set_visited headL r.2.1 N_H w cid hr1_len hw_lt hwU hcid
      have hcard_w := refGraftUnvisCard_set_visited r.2.1 N_H w cid hr1_len hw_lt hwU hcid
      have hr1_lt_q : r.1 < q0.length := by wr_omega
      have hget_q : ∀ i < r.1, (r.2.2.set r.1 w).getD i 0 = r.2.2.getD i 0 := fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simp [hr2_len]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ _ (by wr_omega)]
      have hget_q_self : (r.2.2.set r.1 w).getD r.1 0 = w := by
        rw [List.getD_eq_getElem _ _ (by simp [hr2_len]; wr_omega), List.getElem_set_self]
      have hsum_upd : ∑ i ∈ Finset.Ico tail0 (r.1 + 1), refGraftDegP1 headL ((r.2.2.set r.1 w).getD i 0) =
          (∑ i ∈ Finset.Ico tail0 r.1, refGraftDegP1 headL (r.2.2.getD i 0)) + refGraftDegP1 headL w := by
        rw [Finset.sum_Ico_succ_top ht_le, hget_q_self]
        congr 1; refine Finset.sum_congr rfl fun i hi => ?_
        rw [hget_q i (Finset.mem_Ico.mp hi).2]
      dsimp only
      refine ⟨by wr_omega, by rw [List.length_set, hr1_len], by rw [List.length_set, hr2_len], by wr_omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; rw [hget_q i (by wr_omega)]; exact hq_old i hi
      · intro u huN huVis
        have huw : u ≠ w := by
          intro heq; subst heq; exact huVis (by
            by_contra hne; have := hcomp_old w huN hne; wr_omega)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_ne (Ne.symm huw),
          ← List.getD_eq_getElem _ _ (by rw [hr1_len]; wr_omega)]
        exact hcomp_old u huN huVis
      · intro u huN huUnv
        by_cases huw : u = w
        · subst huw; right
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_ne (Ne.symm huw),
            ← List.getD_eq_getElem _ _ (by rw [hr1_len]; wr_omega)]
          exact hcomp_new u huN huUnv
      · intro j hj
        by_cases hjk : j = k
        · subst hjk
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_self]; wr_omega
        · by_cases heq : adjL.getD (lo + j) 0 = w
          · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_self]; wr_omega
          · have hlt : adjL.getD (lo + j) 0 < N_H := hadj j (by wr_omega)
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_ne (Ne.symm heq),
              ← List.getD_eq_getElem _ _ (by rw [hr1_len]; wr_omega)]
            exact hvis_k j (by wr_omega)
      · intro i hlo hhi
        by_cases hir : i = r.1
        · subst hir; rw [hget_q_self]
          exact ⟨hw_lt, by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_self]⟩
        · rw [hget_q i (by wr_omega)]
          obtain ⟨h1, h2⟩ := hq_new i hlo (by wr_omega)
          refine ⟨h1, ?_⟩
          by_cases heq : r.2.2.getD i 0 = w
          · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_self]
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; wr_omega), List.getElem_set_ne (Ne.symm heq),
              ← List.getD_eq_getElem _ _ (by rw [hr1_len]; wr_omega)]; exact h2
      · rw [hsum_upd]; wr_omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hwU]
      refine ⟨ht_le, hr1_len, hr2_len, hcard_eq, hq_old, hcomp_old, hcomp_new, ?_, hq_new, hpot⟩
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hwU
      · exact hvis_k j (by wr_omega)

lemma refGraftRelaxAdjModel_succ (adjL : List ℕ) (lo N_H cid j tail0 : ℕ) (comp0 q0 : List ℕ) :
    refGraftRelaxAdjModel adjL lo N_H cid (j + 1) tail0 comp0 q0 =
      let r := refGraftRelaxAdjModel adjL lo N_H cid j tail0 comp0 q0
      let w := adjL.getD (lo + j) 0
      if r.2.1.getD w N_H = N_H then
        (r.1 + 1, r.2.1.set w cid, r.2.2.set r.1 w)
      else r := rfl

wram_def refGraftRelaxAdj (pAdj, lo, hi, pCompId, pBfsQ, N_H, cid, tail0) {
  tail := tail0
  e := lo
  while e < hi {
    w := mem[pAdj + e]
    c := mem[pCompId + w]
    if c == N_H {
      mem[pCompId + w] := cid
      mem[pBfsQ + tail] := w
      tail := tail + 1
    }
    e := e + 1
  }
  return tail
}

structure RefGraftRelaxAdjIn where
  N_H : ℕ
  lo : ℕ
  hi : ℕ
  cid : ℕ
  tail0 : ℕ
  adjL : List ℕ
  comp0 : List ℕ
  q0 : List ℕ

def refGraftRelaxAdjSpec (ws : ℕ) : Spec RefGraftRelaxAdjIn where
  pre := fun d args =>
    ⨆ (pAdj : ℕ) (pCompId : ℕ) (pBfsQ : ℕ),
      ⌜args = [pAdj, d.lo, d.hi, pCompId, pBfsQ, d.N_H, d.cid, d.tail0] ∧
        d.lo ≤ d.hi ∧ d.hi ≤ d.adjL.length ∧
        d.comp0.length = d.N_H ∧ d.cid < d.N_H ∧
        d.tail0 + refGraftUnvisCard d.comp0 d.N_H ≤ d.q0.length ∧
        (∀ e, d.lo ≤ e → e < d.hi → d.adjL.getD e 0 < d.N_H) ∧
        d.adjL.length + d.N_H + d.q0.length + 32 < 2 ^ ws⌝ *
      Assn.list pAdj d.adjL * Assn.list pCompId d.comp0 * Assn.list pBfsQ d.q0
  post := fun d args outTail =>
    ⨆ (pAdj : ℕ) (pCompId : ℕ) (pBfsQ : ℕ),
      let r := refGraftRelaxAdjModel d.adjL d.lo d.N_H d.cid (d.hi - d.lo) d.tail0 d.comp0 d.q0
      ⌜args = [pAdj, d.lo, d.hi, pCompId, pBfsQ, d.N_H, d.cid, d.tail0] ∧ outTail = r.1⌝ *
      Assn.list pAdj d.adjL * Assn.list pCompId r.2.1 * Assn.list pBfsQ r.2.2

private irreducible_def RefGraftRelaxAdjInv (d : RefGraftRelaxAdjIn)
    (e tail : ℕ) (compCur qCur : List ℕ) : Prop :=
  let r := refGraftRelaxAdjModel d.adjL d.lo d.N_H d.cid (e - d.lo) d.tail0 d.comp0 d.q0
  d.lo ≤ e ∧ e ≤ d.hi ∧ tail = r.1 ∧ compCur = r.2.1 ∧ qCur = r.2.2

set_option maxHeartbeats 600000 in
theorem refGraftRelaxAdj_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftRelaxAdj) :
    Meets ws prog f ((refGraftRelaxAdjSpec ws).withCost fun d _ => 75 * (d.hi - d.lo) + 35) := by
  sep_enter d with hlo_hi hhi_L hcompL hcid hqCap hadj hws
  sep_words
  have hpA_end : 0 < d.adjL.length → pAdj + d.adjL.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpC_end : 0 < d.N_H → pCompId + d.N_H ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpQ_end : 0 < d.q0.length → pBfsQ + d.q0.length ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- tail := tail0
  sep_step -- e := lo
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pAdj, d.lo, d.hi, pCompId, pBfsQ, d.N_H, d.cid, d.tail0,
       st.2.1, st.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftRelaxAdjInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      75 * (d.hi - st.1) + 12,
      [Assn.list pAdj d.adjL, Assn.list pCompId st.2.2.1, Assn.list pBfsQ st.2.2.2.1]⟩ : SInv))
    (fun st => d.hi - st.1)
    from (d.lo, d.tail0, d.comp0, d.q0, 0, 0) with ⟨e, tail, compCur, qCur, w0, c0⟩
  · rw [RefGraftRelaxAdjInv_def] at hinv
    rcases hinv with ⟨he_lo, he_hi, htail, hcompCur, hqCur⟩
    have he_lt : e < d.hi := by wr_omega
    wr_set j := e - d.lo
    have hj_add : d.lo + j = e := by wr_omega
    have hj1 : e + 1 - d.lo = j + 1 := by wr_omega
    have hprops := refGraftRelaxAdjModel_props [] d.adjL d.lo d.N_H d.cid j hcid
      (fun j' hj' => hadj (d.lo + j') (by wr_omega) (by wr_omega)) d.tail0 d.comp0 d.q0 hcompL hqCap
    have hc_len : compCur.length = d.N_H := by rw [hcompCur, hprops.2.1]
    have hq_len : qCur.length = d.q0.length := by rw [hqCur, hprops.2.2.1]
    wr_set wVal := d.adjL[e]'(by wr_omega)
    have hw_get : d.adjL.getD e 0 = wVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hw_lt : wVal < d.N_H := by rw [← hw_get]; exact hadj e he_lo he_lt
    wr_set cVal := compCur[wVal]'(by wr_omega)
    have hc_get : compCur.getD wVal d.N_H = cVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpA_e : pAdj + e < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    have hpC_w : pCompId + wVal < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- w := mem[pAdj + e]
    have hw1 : w = wVal := hw; subst hw1
    sep_step -- c := mem[pCompId + w]
    sep_step -- if c == N_H
    · have hwU : compCur.getD wVal d.N_H = d.N_H := by rw [hc_get]; exact hcond_1
      have hcard_w := refGraftUnvisCard_set_visited compCur d.N_H wVal d.cid hc_len hw_lt hwU hcid
      have htail_lt_q : tail < qCur.length := by
        have := hprops.2.2.2.1; rw [← htail, ← hcompCur] at this; wr_omega
      have hpQ_t : pBfsQ + tail < 2 ^ ws := by have := hpQ_end (by wr_omega); wr_omega
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- mem[pCompId + w] := cid
      sep_step -- mem[pBfsQ + tail] := w
      sep_step -- tail := tail + 1
      have hinv' : RefGraftRelaxAdjInv d (e + 1) (tail + 1) (compCur.set wVal d.cid) (qCur.set tail wVal) := by
        rw [RefGraftRelaxAdjInv_def]; dsimp only
        rw [hj1, refGraftRelaxAdjModel_succ]; dsimp only
        rw [hj_add, hw_get, ← htail, ← hcompCur, ← hqCur, ite_eq_left_iff.mpr fun h => absurd hwU h]
        exact ⟨by wr_omega, by wr_omega, rfl, rfl, rfl⟩
      sep_step -- e := e + 1
    · have hwV : compCur.getD wVal d.N_H ≠ d.N_H := by rw [hc_get]; exact hcond_1
      sep_step -- skip
      have hinv' : RefGraftRelaxAdjInv d (e + 1) tail compCur qCur := by
        rw [RefGraftRelaxAdjInv_def]; dsimp only
        rw [hj1, refGraftRelaxAdjModel_succ]; dsimp only
        rw [hj_add, hw_get, ← hcompCur, ite_eq_right_iff.mpr fun h => absurd h hwV]
        exact ⟨by wr_omega, by wr_omega, htail, hcompCur, hqCur⟩
      sep_step -- e := e + 1
  · rw [RefGraftRelaxAdjInv_def] at hinv
    rcases hinv with ⟨he_lo, he_hi, htail, hcompCur, hqCur⟩
    have he_eq : e = d.hi := by wr_omega
    subst he_eq; subst htail; subst hcompCur; subst hqCur
    sep_step -- return tail
  · rw [RefGraftRelaxAdjInv_def]; dsimp only; rw [Nat.sub_self]
    exact ⟨le_rfl, hlo_hi, rfl, rfl, rfl⟩

/-- Pure BFS loop from a single source vertex `s`, fuel-bounded by `N_H`. -/
def refGraftBfsOneLoop (headL adjL : List ℕ) (N_H cid : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, _, tail, compId, qL => (tail, compId, qL)
  | fuel + 1, head, tail, compId, qL =>
    if head < tail then
      let u := qL.getD head 0
      let lo := headL.getD u 0
      let hi := headL.getD (u + 1) 0
      let r := refGraftRelaxAdjModel adjL lo N_H cid (hi - lo) tail compId qL
      refGraftBfsOneLoop headL adjL N_H cid fuel (head + 1) r.1 r.2.1 r.2.2
    else (tail, compId, qL)

/-- Complete single-component BFS starting from unvisited `s < N_H`. -/
def refGraftBfsOneModel (headL adjL : List ℕ) (N_H s cid : ℕ) (comp0 q0 : List ℕ) :
    ℕ × List ℕ × List ℕ :=
  refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)

lemma refGraftBfsOneLoop_props (headL adjL : List ℕ) (N_H cid : ℕ)
    (hcid : cid < N_H) (hadj : ∀ u < N_H, ∀ e, headL.getD u 0 ≤ e → e < headL.getD (u + 1) 0 → adjL.getD e 0 < N_H) :
    ∀ fuel head tail (comp0 q0 : List ℕ),
      head ≤ tail →
      comp0.length = N_H →
      tail + refGraftUnvisCard comp0 N_H ≤ q0.length →
      tail + refGraftUnvisCard comp0 N_H ≤ head + fuel →
      (∀ i, head ≤ i → i < tail → q0.getD i 0 < N_H ∧ comp0.getD (q0.getD i 0) N_H = cid) →
      let rf := refGraftBfsOneLoop headL adjL N_H cid fuel head tail comp0 q0
      rf.2.1.length = N_H ∧ rf.2.2.length = q0.length ∧
      tail ≤ rf.1 ∧
      rf.1 + refGraftUnvisCard rf.2.1 N_H = tail + refGraftUnvisCard comp0 N_H ∧
      refGraftUnvisPot headL rf.2.1 N_H ≤
        refGraftUnvisPot headL comp0 N_H + ∑ i ∈ Finset.Ico head tail, refGraftDegP1 headL (q0.getD i 0) ∧
      (∀ u < N_H, comp0.getD u N_H ≠ N_H → rf.2.1.getD u N_H = comp0.getD u N_H) ∧
      (∀ u < N_H, comp0.getD u N_H = N_H → rf.2.1.getD u N_H = N_H ∨ rf.2.1.getD u N_H = cid) ∧
      (∀ i < tail, rf.2.2.getD i 0 = q0.getD i 0) ∧
      (∀ i, head ≤ i → i < rf.1 → rf.2.2.getD i 0 < N_H ∧ rf.2.1.getD (rf.2.2.getD i 0) N_H = cid ∧
        ∀ e, headL.getD (rf.2.2.getD i 0) 0 ≤ e → e < headL.getD (rf.2.2.getD i 0 + 1) 0 →
          rf.2.1.getD (adjL.getD e 0) N_H ≠ N_H) := by
  intro fuel
  induction fuel with
  | zero =>
    intro head tail comp0 q0 hht hcL hqCap hfuel hqOk
    have hEq : head = tail := by wr_omega
    subst head
    dsimp only [refGraftBfsOneLoop]
    rw [Finset.Ico_self, Finset.sum_empty, add_zero]
    exact ⟨hcL, rfl, le_rfl, rfl, le_rfl, fun _ _ _ => rfl, fun _ _ h => Or.inl h, fun _ _ => rfl,
      fun _ h1 h2 => by wr_omega⟩
  | succ fuel ih =>
    intro head tail comp0 q0 hht hcL hqCap hfuel hqOk
    simp only [refGraftBfsOneLoop]
    by_cases hlt : head < tail
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
      wr_set u := q0.getD head 0
      obtain ⟨hu_lt, hu_cid⟩ := hqOk head le_rfl hlt
      wr_set lo := headL.getD u 0
      wr_set hi := headL.getD (u + 1) 0
      have hrp := refGraftRelaxAdjModel_props headL adjL lo N_H cid (hi - lo) hcid
        (fun j hj => hadj u hu_lt (lo + j) (by wr_omega) (by wr_omega)) tail comp0 q0 hcL hqCap
      wr_set r := refGraftRelaxAdjModel adjL lo N_H cid (hi - lo) tail comp0 q0
      rcases hrp with ⟨ht_le, hr1_len, hr2_len, hcard_eq, hq_old, hcomp_old, hcomp_new, hvis_u, hq_new, hpot_r⟩
      have hqOk' : ∀ i, head + 1 ≤ i → i < r.1 → r.2.2.getD i 0 < N_H ∧ r.2.1.getD (r.2.2.getD i 0) N_H = cid := by
        intro i h1 h2
        by_cases hit : i < tail
        · rw [hq_old i hit]
          obtain ⟨h_lt, h_c⟩ := hqOk i (by wr_omega) hit
          exact ⟨h_lt, by rw [hcomp_old _ h_lt (by wr_omega), h_c]⟩
        · exact hq_new i (by wr_omega) h2
      have ih' := ih (head + 1) r.1 r.2.1 r.2.2 (by wr_omega) hr1_len (by rw [hr2_len]; wr_omega) (by wr_omega) hqOk'
      rcases ih' with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9⟩
      have hsum_split : ∑ i ∈ Finset.Ico head tail, refGraftDegP1 headL (q0.getD i 0) =
          refGraftDegP1 headL u + ∑ i ∈ Finset.Ico (head + 1) tail, refGraftDegP1 headL (q0.getD i 0) :=
        Finset.sum_eq_sum_Ico_succ_bot hlt _
      have hsum_cat : ∑ i ∈ Finset.Ico (head + 1) r.1, refGraftDegP1 headL (r.2.2.getD i 0) =
          (∑ i ∈ Finset.Ico (head + 1) tail, refGraftDegP1 headL (q0.getD i 0)) +
          ∑ i ∈ Finset.Ico tail r.1, refGraftDegP1 headL (r.2.2.getD i 0) := by
        rw [← Finset.sum_Ico_consecutive _ (by wr_omega) ht_le]
        congr 1; refine Finset.sum_congr rfl fun i hi => ?_
        rw [hq_old i (Finset.mem_Ico.mp hi).2]
      refine ⟨hf1, by rw [hf2, hr2_len], le_trans ht_le hf3, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_⟩
      · intro v hvN hvVis
        have hr_v := hcomp_old v hvN hvVis
        rw [hf6 v hvN (by rw [hr_v]; exact hvVis), hr_v]
      · intro v hvN hvUnv
        rcases hcomp_new v hvN hvUnv with hU | hC
        · exact hf7 v hvN hU
        · right; rw [hf6 v hvN (by wr_omega), hC]
      · intro i hi; rw [hf8 i (by wr_omega), hq_old i hi]
      · intro i hlo_i hhi_i
        by_cases hih : i = head
        · subst i
          have hqi : (refGraftBfsOneLoop headL adjL N_H cid fuel (head + 1) r.1 r.2.1 r.2.2).2.2.getD head 0 = u := by
            rw [hf8 head (by wr_omega), hq_old head hlt]
          rw [hqi]
          refine ⟨hu_lt, ?_, fun e he1 he2 => ?_⟩
          · have hu_ne : comp0.getD u N_H ≠ N_H := by
              change comp0.getD (q0.getD head 0) N_H ≠ N_H; wr_omega
            have hr_u := hcomp_old u hu_lt hu_ne
            rw [hf6 u hu_lt (by wr_omega), hr_u, hu_cid]
          · have hv_r := hvis_u (e - lo) (by wr_omega)
            rw [show lo + (e - lo) = e by wr_omega] at hv_r
            have hw_lt : adjL.getD e 0 < N_H := hadj u hu_lt e he1 he2
            rw [hf6 _ hw_lt hv_r]; exact hv_r
        · exact hf9 i (by wr_omega) hhi_i
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
      have hEq : head = tail := by wr_omega
      subst head
      dsimp only
      rw [Finset.Ico_self, Finset.sum_empty, add_zero]
      exact ⟨hcL, rfl, le_rfl, rfl, le_rfl, fun _ _ _ => rfl, fun _ _ h => Or.inl h, fun _ _ => rfl,
        fun _ h1 h2 => by wr_omega⟩

wram_def refGraftBfsOneComp (relaxP : ℕ) (pHead, pAdj, pCompId, pBfsQ, N_H, s, cid) {
  mem[pCompId + s] := cid
  mem[pBfsQ + 0] := s
  head := 0
  tail := 1
  while head < tail {
    u := mem[pBfsQ + head]
    lo := mem[pHead + u]
    hi := mem[pHead + u + 1]
    tail := relaxP(pAdj, lo, hi, pCompId, pBfsQ, N_H, cid, tail)
    head := head + 1
  }
  return tail
}

structure RefGraftBfsOneIn where
  N_H : ℕ
  s : ℕ
  cid : ℕ
  headL : List ℕ
  adjL : List ℕ
  comp0 : List ℕ
  q0 : List ℕ

def refGraftBfsOneCompSpec (ws : ℕ) : Spec RefGraftBfsOneIn where
  pre := fun d args =>
    ⨆ (pHead : ℕ) (pAdj : ℕ) (pCompId : ℕ) (pBfsQ : ℕ),
      ⌜args = [pHead, pAdj, pCompId, pBfsQ, d.N_H, d.s, d.cid] ∧
        d.s < d.N_H ∧ d.cid < d.N_H ∧
        d.headL.length = d.N_H + 1 ∧ d.comp0.length = d.N_H ∧
        d.comp0.getD d.s d.N_H = d.N_H ∧
        refGraftUnvisCard d.comp0 d.N_H ≤ d.q0.length ∧
        (∀ u < d.N_H, d.headL.getD u 0 ≤ d.headL.getD (u + 1) 0 ∧ d.headL.getD (u + 1) 0 ≤ d.adjL.length ∧
          ∀ e, d.headL.getD u 0 ≤ e → e < d.headL.getD (u + 1) 0 → d.adjL.getD e 0 < d.N_H) ∧
        d.adjL.length + d.N_H + d.q0.length + 64 < 2 ^ ws⌝ *
      Assn.list pHead d.headL * Assn.list pAdj d.adjL *
      Assn.list pCompId d.comp0 * Assn.list pBfsQ d.q0
  post := fun d args outTail =>
    ⨆ (pHead : ℕ) (pAdj : ℕ) (pCompId : ℕ) (pBfsQ : ℕ),
      let rf := refGraftBfsOneModel d.headL d.adjL d.N_H d.s d.cid d.comp0 d.q0
      ⌜args = [pHead, pAdj, pCompId, pBfsQ, d.N_H, d.s, d.cid] ∧ outTail = rf.1⌝ *
      Assn.list pHead d.headL * Assn.list pAdj d.adjL *
      Assn.list pCompId rf.2.1 * Assn.list pBfsQ rf.2.2

private irreducible_def RefGraftBfsOneInv (d : RefGraftBfsOneIn)
    (head tail : ℕ) (compCur qCur : List ℕ) : Prop :=
  head ≤ tail ∧ compCur.length = d.N_H ∧ qCur.length = d.q0.length ∧
  tail + refGraftUnvisCard compCur d.N_H = refGraftUnvisCard d.comp0 d.N_H ∧
  (∀ i, head ≤ i → i < tail → qCur.getD i 0 < d.N_H ∧ compCur.getD (qCur.getD i 0) d.N_H = d.cid) ∧
  refGraftBfsOneLoop d.headL d.adjL d.N_H d.cid (d.N_H - head) head tail compCur qCur =
    refGraftBfsOneModel d.headL d.adjL d.N_H d.s d.cid d.comp0 d.q0

set_option maxHeartbeats 800000 in
theorem refGraftBfsOneComp_meets {ws : ℕ} {prog : Program} {f relaxP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBfsOneComp relaxP))
    (hrel : Meets ws prog relaxP ((refGraftRelaxAdjSpec ws).withCost fun d _ => 75 * (d.hi - d.lo) + 35)) :
    Meets ws prog f ((refGraftBfsOneCompSpec ws).withCost fun d _ =>
      let rf := refGraftBfsOneModel d.headL d.adjL d.N_H d.s d.cid d.comp0 d.q0
      100 * (refGraftUnvisPot d.headL d.comp0 d.N_H - refGraftUnvisPot d.headL rf.2.1 d.N_H) + 60) := by
  sep_enter d with hsN hcid hheadL hcompL hsUnv hqCap hcsr hws
  sep_words
  wr_set rf := refGraftBfsOneModel d.headL d.adjL d.N_H d.s d.cid d.comp0 d.q0
  have hpot_s := refGraftUnvisPot_set_visited d.headL d.comp0 d.N_H d.s d.cid hcompL hsN hsUnv hcid
  have hcard_s := refGraftUnvisCard_set_visited d.comp0 d.N_H d.s d.cid hcompL hsN hsUnv hcid
  have hq0_pos : 0 < d.q0.length := by
    have : 1 ≤ refGraftUnvisCard d.comp0 d.N_H := by wr_omega
    wr_omega
  have hpH_end : pHead + (d.N_H + 1) ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : pCompId + d.N_H ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpQ_end : pBfsQ + d.q0.length ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos hq0_pos); wr_omega
  sep_step -- mem[pCompId + s] := cid
  sep_step -- mem[pBfsQ + 0] := s
  sep_step -- head := 0
  sep_step -- tail := 1
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pHead, pAdj, pCompId, pBfsQ, d.N_H, d.s, d.cid, st.1, st.2.1,
       st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      RefGraftBfsOneInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      100 * (refGraftUnvisPot d.headL st.2.2.1 d.N_H +
        (∑ i ∈ Finset.Ico st.1 st.2.1, refGraftDegP1 d.headL (st.2.2.2.1.getD i 0)) -
        refGraftUnvisPot d.headL rf.2.1 d.N_H) + 12,
      [Assn.list pHead d.headL, Assn.list pAdj d.adjL,
       Assn.list pCompId st.2.2.1, Assn.list pBfsQ st.2.2.2.1]⟩ : SInv))
    (fun st => d.N_H - st.1)
    from (0, 1, d.comp0.set d.s d.cid, d.q0.set 0 d.s, 0, 0, 0)
    with ⟨head, tail, compCur, qCur, u0, lo0, hi0⟩
  · rw [RefGraftBfsOneInv_def] at hinv
    rcases hinv with ⟨hht, hc_len, hq_len, hcard_cur, hqOk, hloop_eq⟩
    have hlt : head < tail := hcond
    have hcard_le_N : refGraftUnvisCard d.comp0 d.N_H ≤ d.N_H := by
      calc refGraftUnvisCard d.comp0 d.N_H ≤ (Finset.range d.N_H).card := Finset.card_filter_le ..
        _ = d.N_H := Finset.card_range d.N_H
    have htail_le_N : tail ≤ d.N_H := by wr_omega
    have hhead_lt_N : head < d.N_H := by wr_omega
    have hfuel_succ : d.N_H - head = (d.N_H - (head + 1)) + 1 := by wr_omega
    wr_set uVal := qCur[head]'(by wr_omega)
    have hu_get : qCur.getD head 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hu_lt, hu_cid⟩ := hqOk head le_rfl hlt
    rw [hu_get] at hu_lt hu_cid
    obtain ⟨hlo_hi, hhi_adj, hadj_u⟩ := hcsr uVal hu_lt
    wr_set loVal := d.headL[uVal]'(by wr_omega)
    wr_set hiVal := d.headL[uVal + 1]'(by wr_omega)
    have hlo_get : d.headL.getD uVal 0 = loVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hhi_get : d.headL.getD (uVal + 1) 0 = hiVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpQ_h : pBfsQ + head < 2 ^ ws := by wr_omega
    have hpH_u : pHead + uVal < 2 ^ ws := by wr_omega
    have hpH_u1 : pHead + uVal + 1 < 2 ^ ws := by wr_omega
    have hrp := refGraftRelaxAdjModel_props d.headL d.adjL loVal d.N_H d.cid (hiVal - loVal) hcid
      (fun j hj => hadj_u (loVal + j) (by rw [hlo_get]; wr_omega) (by rw [hhi_get]; wr_omega))
      tail compCur qCur hc_len (by wr_omega)
    wr_set r := refGraftRelaxAdjModel d.adjL loVal d.N_H d.cid (hiVal - loVal) tail compCur qCur
    rcases hrp with ⟨ht_le, hr1_len, hr2_len, hcard_r, hq_old, hcomp_old, hcomp_new, hvis_u, hq_new, hpot_r⟩
    have hqOk' : ∀ i, head + 1 ≤ i → i < r.1 → r.2.2.getD i 0 < d.N_H ∧ r.2.1.getD (r.2.2.getD i 0) d.N_H = d.cid := by
      intro i h1 h2
      by_cases hit : i < tail
      · rw [hq_old i hit]
        obtain ⟨h_lt, h_c⟩ := hqOk i (by wr_omega) hit
        exact ⟨h_lt, by rw [hcomp_old _ h_lt (by wr_omega), h_c]⟩
      · exact hq_new i (by wr_omega) h2
    have hloop_nxt : refGraftBfsOneLoop d.headL d.adjL d.N_H d.cid (d.N_H - (head + 1)) (head + 1) r.1 r.2.1 r.2.2 = rf := by
      rw [hfuel_succ] at hloop_eq
      dsimp only [rf]; rw [← hloop_eq]; dsimp only [refGraftBfsOneLoop]
      rw [ite_eq_left_iff.mpr fun h => absurd hlt h, hu_get, hlo_get, hhi_get]
    -- Potential conservation: `pot(cur) + sum(head..tail) = degP1(u) + (pot(r) + sum(head+1..r.1))`
    have hsum_split : ∑ i ∈ Finset.Ico head tail, refGraftDegP1 d.headL (qCur.getD i 0) =
        refGraftDegP1 d.headL uVal + ∑ i ∈ Finset.Ico (head + 1) tail, refGraftDegP1 d.headL (qCur.getD i 0) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hu_get]
    have hsum_cat : ∑ i ∈ Finset.Ico (head + 1) r.1, refGraftDegP1 d.headL (r.2.2.getD i 0) =
        (∑ i ∈ Finset.Ico (head + 1) tail, refGraftDegP1 d.headL (qCur.getD i 0)) +
        ∑ i ∈ Finset.Ico tail r.1, refGraftDegP1 d.headL (r.2.2.getD i 0) := by
      rw [← Finset.sum_Ico_consecutive _ (by wr_omega) ht_le]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      rw [hq_old i (Finset.mem_Ico.mp hi).2]
    have hpot_ge_rf : refGraftUnvisPot d.headL rf.2.1 d.N_H ≤
        refGraftUnvisPot d.headL r.2.1 d.N_H + ∑ i ∈ Finset.Ico (head + 1) r.1, refGraftDegP1 d.headL (r.2.2.getD i 0) := by
      have hlp := refGraftBfsOneLoop_props d.headL d.adjL d.N_H d.cid hcid
        (fun x hx => (hcsr x hx).2.2) (d.N_H - (head + 1)) (head + 1) r.1 r.2.1 r.2.2
        (by wr_omega) hr1_len (by rw [hr2_len]; wr_omega) (by wr_omega) hqOk'
      rw [hloop_nxt] at hlp; exact hlp.2.2.2.2.1
    have hdeg_eq : refGraftDegP1 d.headL uVal = (hiVal - loVal) + 1 := by
      unfold refGraftDegP1; rw [hlo_get, hhi_get]
    have hpot_eq : refGraftUnvisPot d.headL compCur d.N_H +
          (∑ i ∈ Finset.Ico head tail, refGraftDegP1 d.headL (qCur.getD i 0)) =
        (hiVal - loVal + 1) +
        (refGraftUnvisPot d.headL r.2.1 d.N_H +
          ∑ i ∈ Finset.Ico (head + 1) r.1, refGraftDegP1 d.headL (r.2.2.getD i 0)) := by wr_omega
    have hadj_lo : ∀ e, loVal ≤ e → e < hiVal → d.adjL.getD e 0 < d.N_H :=
      fun e h1 h2 => hadj_u e (by rw [hlo_get]; exact h1) (by rw [hhi_get]; exact h2)
    sep_step -- u := mem[pBfsQ + head]
    sep_step -- lo := mem[pHead + u]
    have hlo1 : lo = loVal := hlo; subst hlo1
    sep_step -- hi := mem[pHead + u + 1]
    have hhi1 : hi = hiVal := hhi; subst hhi1
    sep_step from (RefGraftRelaxAdjIn.mk d.N_H loVal hiVal d.cid tail d.adjL compCur qCur)
    have htail1 : tail_1 = r.1 := htail_1; subst htail1
    have hinv' : RefGraftBfsOneInv d (head + 1) r.1 r.2.1 r.2.2 := by
      rw [RefGraftBfsOneInv_def]
      exact ⟨by wr_omega, hr1_len, by rw [hr2_len, hq_len], by wr_omega, hqOk', hloop_nxt⟩
    sep_step -- head := head + 1
    · dsimp only [r] at hpot_eq ⊢; wr_omega
  · rw [RefGraftBfsOneInv_def] at hinv
    rcases hinv with ⟨hht, hc_len, hq_len, hcard_cur, hqOk, hloop_eq⟩
    have hEq : head = tail := by wr_omega
    subst head
    have hcur_eq_rf : (tail, compCur, qCur) = rf := by
      dsimp only [rf]; rw [← hloop_eq]
      cases hrem : d.N_H - tail with
      | zero => rfl
      | succ f' => simp [refGraftBfsOneLoop]
    have h1 : tail = rf.1 := congrArg Prod.fst hcur_eq_rf
    have h2 : compCur = rf.2.1 := congrArg (fun x => x.2.1) hcur_eq_rf
    have h3 : qCur = rf.2.2 := congrArg (fun x => x.2.2) hcur_eq_rf
    subst h1; subst h2; subst h3
    sep_step -- return tail
  · have hq0_get : (d.q0.set 0 d.s).getD 0 0 = d.s := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega), List.getElem_set_self]
    have hsum0 : ∑ i ∈ Finset.Ico 0 1, refGraftDegP1 d.headL ((d.q0.set 0 d.s).getD i 0) =
        refGraftDegP1 d.headL d.s := by
      rw [Finset.sum_Ico_succ_top (by wr_omega), Finset.Ico_self, Finset.sum_empty, zero_add, hq0_get]
    rw [hsum0, ← hpot_s]; wr_omega
  · rw [RefGraftBfsOneInv_def]
    have hq0_get : (d.q0.set 0 d.s).getD 0 0 = d.s := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega), List.getElem_set_self]
    refine ⟨by wr_omega, by rw [List.length_set, hcompL], by rw [List.length_set], by wr_omega, fun i h1 h2 => ?_, by simp [refGraftBfsOneModel]⟩
    have hi0 : i = 0 := by wr_omega
    subst hi0; rw [hq0_get]
    exact ⟨hsN, by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcompL]; wr_omega), List.getElem_set_self]⟩

/-- Loop 1 of `refGraftBfsComps`: scans `s = 0 .. k - 1` (`k ≤ numV`), running `refGraftBfsOneModel`
whenever `compId[s] = N_H` and marking `isUnb[cid] := 1`, `blkOfCid[cid] := nBlk`. -/
def refGraftBfsUnbLoop (headL adjL : List ℕ) (N_H nBlk : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ × List ℕ × List ℕ
  | 0, cid, compId, isUnb, blkOf, qL => (cid, compId, isUnb, blkOf, qL)
  | s + 1, cid, compId, isUnb, blkOf, qL =>
    let r := refGraftBfsUnbLoop headL adjL N_H nBlk s cid compId isUnb blkOf qL
    if r.2.1.getD s N_H = N_H then
      let rf := refGraftBfsOneModel headL adjL N_H s r.1 r.2.1 r.2.2.2.2
      (r.1 + 1, rf.2.1, r.2.2.1.set r.1 1, r.2.2.2.1.set r.1 nBlk, rf.2.2)
    else r

/-- Loop 2 of `refGraftBfsComps`: scans `bIdx = 0 .. k - 1` (`k ≤ nBlk`), assigning singleton
blocked `cid` whenever `compId[numV + bIdx] = N_H` (`isUnb[cid] := 0`, `blkOfCid[cid] := bIdx`). -/
def refGraftBfsBlkLoop (numV N_H : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0, cid, compId, isUnb, blkOf => (cid, compId, isUnb, blkOf)
  | bIdx + 1, cid, compId, isUnb, blkOf =>
    let r := refGraftBfsBlkLoop numV N_H bIdx cid compId isUnb blkOf
    let v := numV + bIdx
    if r.2.1.getD v N_H = N_H then
      (r.1 + 1, r.2.1.set v r.1, r.2.2.1.set r.1 0, r.2.2.2.set r.1 bIdx)
    else r

/-- Full Phase 1 BFS components model. -/
def refGraftBfsCompsModel (numV nBlk : ℕ) (headL adjL isUnb0 blkOf0 q0 : List ℕ) :
    ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  let N_H := numV + nBlk
  let r1 := refGraftBfsUnbLoop headL adjL N_H nBlk numV 0 (List.replicate N_H N_H) isUnb0 blkOf0 q0
  let r2 := refGraftBfsBlkLoop numV N_H nBlk r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1
  (r2.1, r2.2.1, r2.2.2.1, r2.2.2.2, r1.2.2.2.2)

lemma refGraftBfsUnbLoop_props (headL adjL : List ℕ) (numV nBlk : ℕ)
    (hcsr : ∀ u < numV + nBlk, headL.getD u 0 ≤ headL.getD (u + 1) 0 ∧ headL.getD (u + 1) 0 ≤ adjL.length ∧
      ∀ e, headL.getD u 0 ≤ e → e < headL.getD (u + 1) 0 → adjL.getD e 0 < numV + nBlk)
    (isUnb0 blkOf0 q0 : List ℕ) (hqL : numV + nBlk ≤ q0.length) :
    ∀ k ≤ numV,
      let N_H := numV + nBlk
      let r := refGraftBfsUnbLoop headL adjL N_H nBlk k 0 (List.replicate N_H N_H) isUnb0 blkOf0 q0
      r.1 + refGraftUnvisCard r.2.1 N_H ≤ N_H ∧
      r.2.1.length = N_H ∧ r.2.2.1.length = isUnb0.length ∧
      r.2.2.2.1.length = blkOf0.length ∧ r.2.2.2.2.length = q0.length ∧
      refGraftUnvisPot headL r.2.1 N_H ≤ refGraftUnvisPot headL (List.replicate N_H N_H) N_H ∧
      (∀ u < k, r.2.1.getD u N_H < r.1) ∧
      (∀ u < N_H, r.2.1.getD u N_H = N_H ∨ r.2.1.getD u N_H < r.1) := by
  intro k hk
  wr_set N_H := numV + nBlk
  induction k with
  | zero =>
    dsimp only [refGraftBfsUnbLoop]
    rw [zero_add, List.length_replicate]
    refine ⟨by calc refGraftUnvisCard (List.replicate N_H N_H) N_H ≤ (Finset.range N_H).card := Finset.card_filter_le ..
        _ = N_H := Finset.card_range N_H,
      rfl, rfl, rfl, rfl, le_rfl, fun _ h => by wr_omega, fun u hu => Or.inl (by
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate])⟩
  | succ k ih =>
    obtain ⟨hcard_le, hcL, huL, hbL, hqL', hpot_le, hvis_k, hall_lt⟩ := ih (by wr_omega)
    dsimp only [refGraftBfsUnbLoop]
    wr_set r := refGraftBfsUnbLoop headL adjL N_H nBlk k 0 (List.replicate N_H N_H) isUnb0 blkOf0 q0
    by_cases hkU : r.2.1.getD k N_H = N_H
    · rw [ite_eq_left_iff.mpr fun h => absurd hkU h]
      dsimp only [refGraftBfsOneModel]
      have hcard_pos : 1 ≤ refGraftUnvisCard r.2.1 N_H :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hkU⟩⟩
      have hcid_lt : r.1 < N_H := by wr_omega
      have hcard_s := refGraftUnvisCard_set_visited r.2.1 N_H k r.1 hcL (by wr_omega) hkU hcid_lt
      have hpot_s := refGraftUnvisPot_set_visited headL r.2.1 N_H k r.1 hcL (by wr_omega) hkU hcid_lt
      have hq_set : (r.2.2.2.2.set 0 k).getD 0 0 = k := by
        rw [List.getD_eq_getElem _ _ (by simp [hqL']; wr_omega), List.getElem_set_self]
      have hlp := refGraftBfsOneLoop_props headL adjL N_H r.1 hcid_lt
        (fun x hx => (hcsr x hx).2.2) N_H 0 1 (r.2.1.set k r.1) (r.2.2.2.2.set 0 k)
        (by wr_omega) (by simp [hcL]) (by simp [hqL']; wr_omega) (by wr_omega)
        (fun i h1 h2 => by
          have hi0 : i = 0 := by wr_omega
          subst hi0; rw [hq_set]
          exact ⟨by wr_omega, by rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self]⟩)
      rcases hlp with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, _, _⟩
      have hsum0 : ∑ i ∈ Finset.Ico 0 1, refGraftDegP1 headL ((r.2.2.2.2.set 0 k).getD i 0) =
          refGraftDegP1 headL k := by
        rw [Finset.sum_Ico_succ_top (by wr_omega), Finset.Ico_self, Finset.sum_empty, zero_add, hq_set]
      rw [hsum0, hpot_s] at hf5
      refine ⟨by wr_omega, hf1, by simp [huL], by simp [hbL], by rw [hf2, List.length_set, hqL'],
        le_trans hf5 hpot_le, ?_, ?_⟩
      · intro u hu
        by_cases huk : u = k
        · subst u
          have h1 : (r.2.1.set k r.1).getD k N_H = r.1 := by
            rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self]
          rw [hf6 k (by wr_omega) (by rw [h1]; wr_omega), h1]; wr_omega
        · have hu_lt := hvis_k u (by wr_omega)
          have h1 : (r.2.1.set k r.1).getD u N_H = r.2.1.getD u N_H := by
            rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_ne (Ne.symm huk),
              ← List.getD_eq_getElem _ _ (by wr_omega)]
          rw [hf6 u (by wr_omega) (by rw [h1]; wr_omega), h1]; wr_omega
      · intro u hu
        by_cases huk : u = k
        · subst u
          have h1 : (r.2.1.set k r.1).getD k N_H = r.1 := by
            rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_self]
          right; rw [hf6 k (by wr_omega) (by rw [h1]; wr_omega), h1]; wr_omega
        · have h1 : (r.2.1.set k r.1).getD u N_H = r.2.1.getD u N_H := by
            rw [List.getD_eq_getElem _ _ (by simp [hcL]; wr_omega), List.getElem_set_ne (Ne.symm huk),
              ← List.getD_eq_getElem _ _ (by wr_omega)]
          rcases hall_lt u hu with hU | hV
          · rcases hf7 u hu (by rw [h1]; exact hU) with hU' | hC'
            · exact Or.inl hU'
            · right; wr_omega
          · right; rw [hf6 u hu (by rw [h1]; wr_omega), h1]; wr_omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hkU]
      refine ⟨hcard_le, hcL, huL, hbL, hqL', hpot_le, ?_, hall_lt⟩
      intro u hu
      by_cases huk : u = k
      · subst u; rcases hall_lt k (by wr_omega) with hU | hV; exact absurd hU hkU; exact hV
      · exact hvis_k u (by wr_omega)

lemma refGraftBfsBlkLoop_props (numV nBlk : ℕ) (cid0 : ℕ) (comp0 isUnb0 blkOf0 : List ℕ)
    (hcL : comp0.length = numV + nBlk) (hcard0 : cid0 + refGraftUnvisCard comp0 (numV + nBlk) ≤ numV + nBlk) :
    ∀ k ≤ nBlk,
      let N_H := numV + nBlk
      let r := refGraftBfsBlkLoop numV N_H k cid0 comp0 isUnb0 blkOf0
      r.1 + refGraftUnvisCard r.2.1 N_H ≤ N_H ∧
      r.2.1.length = N_H ∧ r.2.2.1.length = isUnb0.length ∧ r.2.2.2.length = blkOf0.length := by
  intro k hk
  wr_set N_H := numV + nBlk
  induction k with
  | zero => exact ⟨hcard0, hcL, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hcard_le, hcL', huL, hbL⟩ := ih (by wr_omega)
    simp only [refGraftBfsBlkLoop]
    wr_set r := refGraftBfsBlkLoop numV N_H k cid0 comp0 isUnb0 blkOf0
    by_cases hvU : r.2.1.getD (numV + k) N_H = N_H
    · rw [ite_eq_left_iff.mpr fun h => absurd hvU h]
      have hpos : 1 ≤ refGraftUnvisCard r.2.1 N_H :=
        Finset.card_pos.mpr ⟨numV + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hvU⟩⟩
      have hcid_lt : r.1 < N_H := by wr_omega
      have hdrop := refGraftUnvisCard_set_visited r.2.1 N_H (numV + k) r.1 hcL' (by wr_omega) hvU hcid_lt
      dsimp only
      exact ⟨by wr_omega, by simp [hcL'], by simp [huL], by simp [hbL]⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hvU]
      exact ⟨hcard_le, hcL', huL, hbL⟩

wram_def refGraftBfsUnbPass (bfsOneP : ℕ)
    (numV, nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ) {
  N_H := numV + nBlk
  cid := 0
  s := 0
  while s < numV {
    c := mem[pCompId + s]
    if c == N_H {
      _t := bfsOneP(pHead, pAdj, pCompId, pBfsQ, N_H, s, cid)
      mem[pIsUnb + cid] := 1
      mem[pBlkOfCid + cid] := nBlk
      cid := cid + 1
    }
    s := s + 1
  }
  return cid
}

wram_def refGraftBfsBlkPass (numV, nBlk, cid0, pCompId, pIsUnb, pBlkOfCid) {
  N_H := numV + nBlk
  cid := cid0
  b := 0
  while b < nBlk {
    v := numV + b
    c := mem[pCompId + v]
    if c == N_H {
      mem[pCompId + v] := cid
      mem[pIsUnb + cid] := 0
      mem[pBlkOfCid + cid] := b
      cid := cid + 1
    }
    b := b + 1
  }
  return cid
}

wram_def refGraftBfsComps (fillP unbPassP blkPassP : ℕ)
    (numV, nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ) {
  N_H := numV + nBlk
  _r0 := fillP(pCompId, N_H, N_H)
  cid1 := unbPassP(numV, nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ)
  cid2 := blkPassP(numV, nBlk, cid1, pCompId, pIsUnb, pBlkOfCid)
  return cid2
}

structure RefGraftBfsCompsIn where
  numV : ℕ
  nBlk : ℕ
  headL : List ℕ
  adjL : List ℕ
  compInit : List ℕ
  isUnb0 : List ℕ
  blkOf0 : List ℕ
  q0 : List ℕ

def refGraftBfsUnbPassSpec (ws : ℕ) : Spec RefGraftBfsCompsIn where
  pre := fun d args =>
    ⨆ (pHead : ℕ) (pAdj : ℕ) (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ) (pBfsQ : ℕ),
      let N_H := d.numV + d.nBlk
      ⌜args = [d.numV, d.nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ] ∧
        d.headL.length = N_H + 1 ∧
        d.compInit = List.replicate N_H N_H ∧
        d.isUnb0.length = N_H ∧ d.blkOf0.length = N_H ∧ N_H ≤ d.q0.length ∧
        (∀ u < N_H, d.headL.getD u 0 ≤ d.headL.getD (u + 1) 0 ∧ d.headL.getD (u + 1) 0 ≤ d.adjL.length ∧
          ∀ e, d.headL.getD u 0 ≤ e → e < d.headL.getD (u + 1) 0 → d.adjL.getD e 0 < N_H) ∧
        d.adjL.length + N_H + d.q0.length + 64 < 2 ^ ws⌝ *
      Assn.list pHead d.headL * Assn.list pAdj d.adjL * Assn.list pCompId d.compInit *
      Assn.list pIsUnb d.isUnb0 * Assn.list pBlkOfCid d.blkOf0 * Assn.list pBfsQ d.q0
  post := fun d args outCid =>
    ⨆ (pHead : ℕ) (pAdj : ℕ) (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ) (pBfsQ : ℕ),
      let N_H := d.numV + d.nBlk
      let r := refGraftBfsUnbLoop d.headL d.adjL N_H d.nBlk d.numV 0 (List.replicate N_H N_H) d.isUnb0 d.blkOf0 d.q0
      ⌜args = [d.numV, d.nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ] ∧ outCid = r.1⌝ *
      Assn.list pHead d.headL * Assn.list pAdj d.adjL * Assn.list pCompId r.2.1 *
      Assn.list pIsUnb r.2.2.1 * Assn.list pBlkOfCid r.2.2.2.1 * Assn.list pBfsQ r.2.2.2.2

private irreducible_def RefGraftBfsUnbPassInv (d : RefGraftBfsCompsIn)
    (s cid : ℕ) (compCur isUnbCur blkOfCur qCur : List ℕ) : Prop :=
  let N_H := d.numV + d.nBlk
  let r := refGraftBfsUnbLoop d.headL d.adjL N_H d.nBlk s 0 (List.replicate N_H N_H) d.isUnb0 d.blkOf0 d.q0
  s ≤ d.numV ∧ cid = r.1 ∧ compCur = r.2.1 ∧ isUnbCur = r.2.2.1 ∧ blkOfCur = r.2.2.2.1 ∧ qCur = r.2.2.2.2

set_option maxHeartbeats 800000 in
theorem refGraftBfsUnbPass_meets {ws : ℕ} {prog : Program} {f bfsOneP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBfsUnbPass bfsOneP))
    (hbfs : Meets ws prog bfsOneP ((refGraftBfsOneCompSpec ws).withCost fun d _ =>
      let rf := refGraftBfsOneModel d.headL d.adjL d.N_H d.s d.cid d.comp0 d.q0
      100 * (refGraftUnvisPot d.headL d.comp0 d.N_H - refGraftUnvisPot d.headL rf.2.1 d.N_H) + 60)) :
    Meets ws prog f ((refGraftBfsUnbPassSpec ws).withCost fun d _ =>
      let N_H := d.numV + d.nBlk
      100 * refGraftUnvisPot d.headL (List.replicate N_H N_H) N_H + 140 * d.numV + 40) := by
  sep_enter d with hheadL hcompInit hisUL hblkL hqL hcsr hws
  sep_words
  wr_set N_H := d.numV + d.nBlk
  have hpC_end : 0 < N_H → pCompId + N_H ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hcompInit, List.length_replicate]; exact h))
    rw [hcompInit, List.length_replicate] at this; exact this
  have hpU_end : 0 < N_H → pIsUnb + N_H ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpB_end : 0 < N_H → pBlkOfCid + N_H ≤ 2 ^ ws := fun h => by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- N_H := numV + nBlk
  have hNH1 : N_H_1 = N_H := hN_H_1; subst hNH1
  sep_step -- cid := 0
  sep_step -- s := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[d.numV, d.nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ,
       N_H, st.2.1, st.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      RefGraftBfsUnbPassInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1,
      100 * refGraftUnvisPot d.headL st.2.2.1 N_H + 140 * (d.numV - st.1) + 12,
      [Assn.list pHead d.headL, Assn.list pAdj d.adjL, Assn.list pCompId st.2.2.1,
       Assn.list pIsUnb st.2.2.2.1, Assn.list pBlkOfCid st.2.2.2.2.1, Assn.list pBfsQ st.2.2.2.2.2.1]⟩ : SInv))
    (fun st => d.numV - st.1)
    from (0, 0, d.compInit, d.isUnb0, d.blkOf0, d.q0, 0, 0)
    with ⟨s, cid, compCur, isUnbCur, blkOfCur, qCur, c0, t0⟩
  · rw [RefGraftBfsUnbPassInv_def] at hinv
    rcases hinv with ⟨hs_le, hcid, hcompCur, hisUCur, hblkCur, hqCur⟩
    have hs_lt : s < d.numV := by wr_omega
    have hprops := refGraftBfsUnbLoop_props d.headL d.adjL d.numV d.nBlk hcsr d.isUnb0 d.blkOf0 d.q0 hqL s (by wr_omega)
    rcases hprops with ⟨hcard_le, hc_len, hu_len, hb_len, hq_len, _, _, _⟩
    have hcard_le' : cid + refGraftUnvisCard compCur N_H ≤ N_H := by rw [hcid, hcompCur]; exact hcard_le
    have hc_len' : compCur.length = N_H := by rw [hcompCur]; exact hc_len
    have hu_len' : isUnbCur.length = N_H := by rw [hisUCur, hu_len, hisUL]
    have hb_len' : blkOfCur.length = N_H := by rw [hblkCur, hb_len, hblkL]
    have hq_len' : qCur.length = d.q0.length := by rw [hqCur]; exact hq_len
    wr_set cVal := compCur[s]'(by wr_omega)
    have hc_get : compCur.getD s N_H = cVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpC_s : pCompId + s < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- c := mem[pCompId + s]
    sep_step -- if c == N_H
    · have hsU : compCur.getD s N_H = N_H := by rw [hc_get]; exact hcond_1
      have hpos_card : 1 ≤ refGraftUnvisCard compCur N_H :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hsU⟩⟩
      have hcid_lt : cid < N_H := by wr_omega
      have hpU_c : pIsUnb + cid < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
      have hpB_c : pBlkOfCid + cid < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
      have hcard_le_q : refGraftUnvisCard compCur N_H ≤ qCur.length := by wr_omega
      have hpot_drop_le : refGraftUnvisPot d.headL (refGraftBfsOneModel d.headL d.adjL N_H s cid compCur qCur).2.1 N_H ≤
          refGraftUnvisPot d.headL compCur N_H := by
        have hpot_s := refGraftUnvisPot_set_visited d.headL compCur N_H s cid hc_len' (by wr_omega) hsU hcid_lt
        have hcard_s := refGraftUnvisCard_set_visited compCur N_H s cid hc_len' (by wr_omega) hsU hcid_lt
        have hq_set : (qCur.set 0 s).getD 0 0 = s := by
          rw [List.getD_eq_getElem _ _ (by simp [hq_len']; wr_omega), List.getElem_set_self]
        have hlp := refGraftBfsOneLoop_props d.headL d.adjL N_H cid hcid_lt
          (fun x hx => (hcsr x hx).2.2) N_H 0 1 (compCur.set s cid) (qCur.set 0 s)
          (by wr_omega) (by simp [hc_len']) (by simp [hq_len']; wr_omega) (by wr_omega)
          (fun i h1 h2 => by
            have hi0 : i = 0 := by wr_omega
            subst hi0; rw [hq_set]
            exact ⟨by wr_omega, by rw [List.getD_eq_getElem _ _ (by simp [hc_len']; wr_omega), List.getElem_set_self]⟩)
        have hsum0 : ∑ i ∈ Finset.Ico 0 1, refGraftDegP1 d.headL ((qCur.set 0 s).getD i 0) =
            refGraftDegP1 d.headL s := by
          rw [Finset.sum_Ico_succ_top (by wr_omega), Finset.Ico_self, Finset.sum_empty, zero_add, hq_set]
        have := hlp.2.2.2.2.1; rw [hsum0, hpot_s] at this; exact this
      sep_step -- seq_assoc
      sep_step from (RefGraftBfsOneIn.mk N_H s cid d.headL d.adjL compCur qCur)
      sep_step -- seq_assoc
      sep_step -- mem[pIsUnb + cid] := 1
      sep_step -- seq_assoc
      sep_step -- mem[pBlkOfCid + cid] := nBlk
      sep_step -- cid := cid + 1
      have hinv' : RefGraftBfsUnbPassInv d (s + 1) (cid + 1)
          (refGraftBfsOneModel d.headL d.adjL N_H s cid compCur qCur).2.1
          (isUnbCur.set cid 1) (blkOfCur.set cid d.nBlk)
          (refGraftBfsOneModel d.headL d.adjL N_H s cid compCur qCur).2.2 := by
        rw [RefGraftBfsUnbPassInv_def]; dsimp only [refGraftBfsUnbLoop]
        rw [← hcid, ← hcompCur, ← hisUCur, ← hblkCur, ← hqCur, ite_eq_left_iff.mpr fun h => absurd hsU h]
        exact ⟨by wr_omega, rfl, rfl, rfl, rfl, rfl⟩
      sep_step -- s := s + 1
    · have hsV : compCur.getD s N_H ≠ N_H := by rw [hc_get]; exact hcond_1
      sep_step -- skip
      have hinv' : RefGraftBfsUnbPassInv d (s + 1) cid compCur isUnbCur blkOfCur qCur := by
        rw [RefGraftBfsUnbPassInv_def]; dsimp only [refGraftBfsUnbLoop]
        rw [← hcompCur, ite_eq_right_iff.mpr fun h => absurd h hsV]
        exact ⟨by wr_omega, hcid, hcompCur, hisUCur, hblkCur, hqCur⟩
      sep_step -- s := s + 1
  · rw [RefGraftBfsUnbPassInv_def] at hinv
    rcases hinv with ⟨hs_le, hcid, hcompCur, hisUCur, hblkCur, hqCur⟩
    have hs_eq : s = d.numV := by wr_omega
    subst hs_eq; subst hcid; subst hcompCur; subst hisUCur; subst hblkCur; subst hqCur
    sep_step -- return cid
  · rw [hcompInit]; push_cast; wr_omega
  · rw [RefGraftBfsUnbPassInv_def]; dsimp only [refGraftBfsUnbLoop]
    exact ⟨Nat.zero_le _, rfl, hcompInit, rfl, rfl, rfl⟩

structure RefGraftBfsBlkPassIn where
  numV : ℕ
  nBlk : ℕ
  cid0 : ℕ
  comp0 : List ℕ
  isUnb0 : List ℕ
  blkOf0 : List ℕ

def refGraftBfsBlkPassSpec (ws : ℕ) : Spec RefGraftBfsBlkPassIn where
  pre := fun d args =>
    ⨆ (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ),
      let N_H := d.numV + d.nBlk
      ⌜args = [d.numV, d.nBlk, d.cid0, pCompId, pIsUnb, pBlkOfCid] ∧
        d.comp0.length = N_H ∧ d.isUnb0.length = N_H ∧ d.blkOf0.length = N_H ∧
        d.cid0 + refGraftUnvisCard d.comp0 N_H ≤ N_H ∧
        N_H + 32 < 2 ^ ws⌝ *
      Assn.list pCompId d.comp0 * Assn.list pIsUnb d.isUnb0 * Assn.list pBlkOfCid d.blkOf0
  post := fun d args outCid =>
    ⨆ (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ),
      let N_H := d.numV + d.nBlk
      let r := refGraftBfsBlkLoop d.numV N_H d.nBlk d.cid0 d.comp0 d.isUnb0 d.blkOf0
      ⌜args = [d.numV, d.nBlk, d.cid0, pCompId, pIsUnb, pBlkOfCid] ∧ outCid = r.1⌝ *
      Assn.list pCompId r.2.1 * Assn.list pIsUnb r.2.2.1 * Assn.list pBlkOfCid r.2.2.2

private irreducible_def RefGraftBfsBlkPassInv (d : RefGraftBfsBlkPassIn)
    (b cid : ℕ) (compCur isUnbCur blkOfCur : List ℕ) : Prop :=
  let N_H := d.numV + d.nBlk
  let r := refGraftBfsBlkLoop d.numV N_H b d.cid0 d.comp0 d.isUnb0 d.blkOf0
  b ≤ d.nBlk ∧ cid = r.1 ∧ compCur = r.2.1 ∧ isUnbCur = r.2.2.1 ∧ blkOfCur = r.2.2.2

set_option maxHeartbeats 600000 in
theorem refGraftBfsBlkPass_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBfsBlkPass) :
    Meets ws prog f ((refGraftBfsBlkPassSpec ws).withCost fun d _ => 85 * d.nBlk + 40) := by
  sep_enter d with hcL huL hbL hcard0 hws
  sep_words
  wr_set N_H := d.numV + d.nBlk
  have hpC_end : 0 < N_H → pCompId + N_H ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpU_end : 0 < N_H → pIsUnb + N_H ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpB_end : 0 < N_H → pBlkOfCid + N_H ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- N_H := numV + nBlk
  have hNH1 : N_H_1 = N_H := hN_H_1; subst hNH1
  sep_step -- cid := cid0
  sep_step -- b := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[d.numV, d.nBlk, d.cid0, pCompId, pIsUnb, pBlkOfCid,
       N_H, st.2.1, st.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      RefGraftBfsBlkPassInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1,
      85 * (d.nBlk - st.1) + 12,
      [Assn.list pCompId st.2.2.1, Assn.list pIsUnb st.2.2.2.1, Assn.list pBlkOfCid st.2.2.2.2.1]⟩ : SInv))
    (fun st => d.nBlk - st.1)
    from (0, d.cid0, d.comp0, d.isUnb0, d.blkOf0, 0, 0)
    with ⟨b, cid, compCur, isUnbCur, blkOfCur, v0, c0⟩
  · rw [RefGraftBfsBlkPassInv_def] at hinv
    rcases hinv with ⟨hb_le, hcid, hcompCur, hisUCur, hblkCur⟩
    have hb_lt : b < d.nBlk := by wr_omega
    have hprops := refGraftBfsBlkLoop_props d.numV d.nBlk d.cid0 d.comp0 d.isUnb0 d.blkOf0 hcL hcard0 b (by wr_omega)
    rcases hprops with ⟨hcard_le, hc_len, hu_len, hb_len⟩
    have hcard_le' : cid + refGraftUnvisCard compCur N_H ≤ N_H := by rw [hcid, hcompCur]; exact hcard_le
    have hc_len' : compCur.length = N_H := by rw [hcompCur]; exact hc_len
    have hu_len' : isUnbCur.length = N_H := by rw [hisUCur, hu_len, huL]
    have hb_len' : blkOfCur.length = N_H := by rw [hblkCur, hb_len, hbL]
    wr_set cVal := compCur[d.numV + b]'(by wr_omega)
    have hc_get : compCur.getD (d.numV + b) N_H = cVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpC_v : pCompId + (d.numV + b) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- v := numV + b
    have hv1 : v = d.numV + b := hv; subst hv1
    sep_step -- c := mem[pCompId + v]
    have hc1 : c = cVal := hc; subst hc1
    sep_step -- if c == N_H
    · have hvU : compCur.getD (d.numV + b) N_H = N_H := by rw [hc_get]; exact hcond_1
      have hpos : 1 ≤ refGraftUnvisCard compCur N_H :=
        Finset.card_pos.mpr ⟨d.numV + b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hvU⟩⟩
      have hcid_lt : cid < N_H := by wr_omega
      have hpU_c : pIsUnb + cid < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
      have hpB_c : pBlkOfCid + cid < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- mem[pCompId + v] := cid
      sep_step -- mem[pIsUnb + cid] := 0
      sep_step -- mem[pBlkOfCid + cid] := b
      sep_step -- cid := cid + 1
      have hinv' : RefGraftBfsBlkPassInv d (b + 1) (cid + 1)
          (compCur.set (d.numV + b) cid) (isUnbCur.set cid 0) (blkOfCur.set cid b) := by
        rw [RefGraftBfsBlkPassInv_def]; dsimp only [refGraftBfsBlkLoop]
        rw [← hcid, ← hcompCur, ← hisUCur, ← hblkCur, ite_eq_left_iff.mpr fun h => absurd hvU h]
        exact ⟨by wr_omega, rfl, rfl, rfl, rfl⟩
      sep_step -- b := b + 1
    · have hvV : compCur.getD (d.numV + b) N_H ≠ N_H := by rw [hc_get]; exact hcond_1
      sep_step -- skip
      have hinv' : RefGraftBfsBlkPassInv d (b + 1) cid compCur isUnbCur blkOfCur := by
        rw [RefGraftBfsBlkPassInv_def]; dsimp only [refGraftBfsBlkLoop]
        rw [← hcompCur, ite_eq_right_iff.mpr fun h => absurd h hvV]
        exact ⟨by wr_omega, hcid, hcompCur, hisUCur, hblkCur⟩
      sep_step -- b := b + 1
  · rw [RefGraftBfsBlkPassInv_def] at hinv
    rcases hinv with ⟨hb_le, hcid, hcompCur, hisUCur, hblkCur⟩
    have hb_eq : b = d.nBlk := by wr_omega
    subst hb_eq; subst hcid; subst hcompCur; subst hisUCur; subst hblkCur
    sep_step -- return cid
  · rw [RefGraftBfsBlkPassInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩

def refGraftBfsCompsSpec (ws : ℕ) : Spec RefGraftBfsCompsIn where
  pre := fun d args =>
    ⨆ (pHead : ℕ) (pAdj : ℕ) (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ) (pBfsQ : ℕ),
      let N_H := d.numV + d.nBlk
      ⌜args = [d.numV, d.nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ] ∧
        d.headL.length = N_H + 1 ∧ d.headL.getD 0 0 = 0 ∧
        d.compInit.length = N_H ∧ d.isUnb0.length = N_H ∧ d.blkOf0.length = N_H ∧ N_H ≤ d.q0.length ∧
        (∀ u < N_H, d.headL.getD u 0 ≤ d.headL.getD (u + 1) 0 ∧ d.headL.getD (u + 1) 0 ≤ d.adjL.length ∧
          ∀ e, d.headL.getD u 0 ≤ e → e < d.headL.getD (u + 1) 0 → d.adjL.getD e 0 < N_H) ∧
        d.adjL.length + N_H + d.q0.length + 64 < 2 ^ ws⌝ *
      Assn.list pHead d.headL * Assn.list pAdj d.adjL * Assn.list pCompId d.compInit *
      Assn.list pIsUnb d.isUnb0 * Assn.list pBlkOfCid d.blkOf0 * Assn.list pBfsQ d.q0
  post := fun d args outNumComps =>
    ⨆ (pHead : ℕ) (pAdj : ℕ) (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ) (pBfsQ : ℕ),
      let r := refGraftBfsCompsModel d.numV d.nBlk d.headL d.adjL d.isUnb0 d.blkOf0 d.q0
      ⌜args = [d.numV, d.nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOfCid, pBfsQ] ∧ outNumComps = r.1⌝ *
      Assn.list pHead d.headL * Assn.list pAdj d.adjL * Assn.list pCompId r.2.1 *
      Assn.list pIsUnb r.2.2.1 * Assn.list pBlkOfCid r.2.2.2.1 * Assn.list pBfsQ r.2.2.2.2

section RefGraftBfsCompsFinal

set_option maxHeartbeats 800000 in
theorem refGraftBfsComps_meets {ws : ℕ} {prog : Program} {f fillP unbPassP blkPassP : ℕ}
    {Kfill : ℕ}
    (hp : prog.procs[f]? = some (refGraftBfsComps fillP unbPassP blkPassP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1)))
    (hunb : Meets ws prog unbPassP ((refGraftBfsUnbPassSpec ws).withCost fun d _ =>
      let N_H := d.numV + d.nBlk
      100 * refGraftUnvisPot d.headL (List.replicate N_H N_H) N_H + 140 * d.numV + 40))
    (hblk : Meets ws prog blkPassP ((refGraftBfsBlkPassSpec ws).withCost fun d _ => 85 * d.nBlk + 40)) :
    Meets ws prog f ((refGraftBfsCompsSpec ws).withCost fun d _ =>
      let N_H := d.numV + d.nBlk
      (Kfill + 240) * N_H + 100 * d.headL.getD N_H 0 + Kfill + 160) := by
  sep_enter d with hheadL hh0 hcompL hisUL hblkL hqL hcsr hws
  sep_words
  wr_set N_H := d.numV + d.nBlk
  have hpot_init : refGraftUnvisPot d.headL (List.replicate N_H N_H) N_H = d.headL.getD N_H 0 + N_H :=
    refGraftUnvisPot_init d.headL N_H (d.headL.getD N_H 0) hh0 rfl (fun u hu => (hcsr u hu).1)
  have hr1_props := refGraftBfsUnbLoop_props d.headL d.adjL d.numV d.nBlk hcsr d.isUnb0 d.blkOf0 d.q0 hqL d.numV le_rfl
  sep_step -- N_H := numV + nBlk
  have hNH1 : N_H_1 = N_H := hN_H_1; subst hNH1
  sep_step from ((d.compInit, N_H))
  sep_step from (RefGraftBfsCompsIn.mk d.numV d.nBlk d.headL d.adjL (List.replicate N_H N_H) d.isUnb0 d.blkOf0 d.q0)
  wr_set r1 := refGraftBfsUnbLoop d.headL d.adjL N_H d.nBlk d.numV 0 (List.replicate N_H N_H) d.isUnb0 d.blkOf0 d.q0
  have hcid1 : cid1 = r1.1 := hcid1; subst hcid1
  rcases hr1_props with ⟨hr1_card, hr1_cL, hr1_uL, hr1_bL, hr1_qL, _, _, _⟩
  have hr1_cL' : r1.2.1.length = N_H := hr1_cL
  have hr1_uL' : r1.2.2.1.length = N_H := by rw [hr1_uL, hisUL]
  have hr1_bL' : r1.2.2.2.1.length = N_H := by rw [hr1_bL, hblkL]
  have hr1_card' : r1.1 + refGraftUnvisCard r1.2.1 N_H ≤ N_H := hr1_card
  have hws_NH : d.numV + d.nBlk + 32 < 2 ^ ws := by wr_omega
  sep_step from (RefGraftBfsBlkPassIn.mk d.numV d.nBlk r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1)
  have hcid2' : cid2 = (refGraftBfsCompsModel d.numV d.nBlk d.headL d.adjL d.isUnb0 d.blkOf0 d.q0).1 := hcid2
  have hmul1 : Kfill * (d.compInit.length + 1) = Kfill * N_H + Kfill := by rw [hcompL]; ring
  have hmul2 : (Kfill + 240) * N_H = Kfill * N_H + 240 * N_H := by ring
  sep_step -- return cid2
  · rw [hpot_init, hmul1, hmul2]; wr_omega

end RefGraftBfsCompsFinal

end RefGraftBfsComps

end MinorDecomp.Dyn
