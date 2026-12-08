module

public import MinorDecomp.Statement.Graph
public import WordRAM.Std.Array
public import WordRAM.Sep.Layouts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time 1-Pass Bucket Edge Deduplicator (`WramRefineDedup`)

Implements and verifies `refDedupGraph` (`O(nX + mRaw + 1)`): given `mRaw` normalized edges
`(rawA[i], rawB[i])` with `rawA[i] < rawB[i] < nX`, performs a 1-pass counting/bucket sort by
first endpoint `a ∈ [0, nX)` and deduplicates second endpoints `b` per bucket using a timestamp
array `seen[b]`, emitting a simple `Graph.encode G` with `G.n = nX`, `G.IsSimple`, `G.m ≤ mRaw`,
and exact adjacency equivalence.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp
open scoped Classical

section RefDedupMath

/-- Flat encoding of an edge list `(u, v)` as `[u₀, v₀, u₁, v₁, ...]`. -/
def dedupFlatPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

lemma dedupFlatPairs_append (ps qs : List (ℕ × ℕ)) :
    dedupFlatPairs (ps ++ qs) = dedupFlatPairs ps ++ dedupFlatPairs qs := by
  simp [dedupFlatPairs]

lemma dedupFlatPairs_singleton (p : ℕ × ℕ) : dedupFlatPairs [p] = [p.1, p.2] := by
  simp [dedupFlatPairs]

lemma dedupFlatPairs_length (ps : List (ℕ × ℕ)) : (dedupFlatPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [dedupFlatPairs]
  | cons p tl ih =>
    simp only [dedupFlatPairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    wr_omega

/-- Counting model: increments `cnt[rawA[i]]` for `i = 0 .. k - 1`. -/
def dedupCountModel (rawA : List ℕ) (cnt0 : List ℕ) : ℕ → List ℕ
  | 0 => cnt0
  | i + 1 =>
    let cur := dedupCountModel rawA cnt0 i
    let a := rawA.getD i 0
    cur.set a (cur.getD a 0 + 1)

lemma dedupCountModel_length (rawA cnt0 : List ℕ) (k : ℕ) :
    (dedupCountModel rawA cnt0 k).length = cnt0.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dedupCountModel, ih]

lemma dedupCountModel_getD (nX : ℕ) (rawA : List ℕ) (k a : ℕ) (ha : a < nX)
    (hraw : ∀ i < k, rawA.getD i 0 < nX) :
    (dedupCountModel rawA (List.replicate nX 0) k).getD a 0 =
      ((List.range k).filter fun i => decide (rawA.getD i 0 = a)).length := by
  induction k with
  | zero =>
    simp [dedupCountModel]
  | succ k ih =>
    dsimp only [dedupCountModel]
    have hlen : (dedupCountModel rawA (List.replicate nX 0) k).length = nX := by
      rw [dedupCountModel_length, List.length_replicate]
    have hak : rawA.getD k 0 < nX := hraw k (Nat.lt_succ_self k)
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
    by_cases heq : rawA.getD k 0 = a
    · rw [heq, List.getD_eq_getElem _ 0 (by rw [List.length_set, hlen]; exact ha),
          List.getElem_set_self, ih (fun i hi => hraw i (by wr_omega))]
      simp
    · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, hlen]; exact ha),
          List.getElem_set_ne heq,
          ← List.getD_eq_getElem _ 0 (by wr_omega), ih (fun i hi => hraw i (by wr_omega))]
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]

/-- Prefix sum of `cnt[0..a)`: `head[a] = ∑_{j < a} cnt[j]`. -/
def dedupHeadList (cnt : List ℕ) : List ℕ :=
  (List.range (cnt.length + 1)).map fun a => (cnt.take a).sum

lemma dedupHeadList_length (cnt : List ℕ) : (dedupHeadList cnt).length = cnt.length + 1 := by
  simp [dedupHeadList]

lemma dedupHeadList_getElem (cnt : List ℕ) {a : ℕ} (ha : a ≤ cnt.length) :
    (dedupHeadList cnt)[a]'(by rw [dedupHeadList_length]; wr_omega) = (cnt.take a).sum := by
  simp [dedupHeadList]

lemma dedupHeadList_succ (cnt : List ℕ) {a : ℕ} (ha : a < cnt.length) :
    (cnt.take (a + 1)).sum = (cnt.take a).sum + cnt[a]'ha := by
  rw [List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some, List.sum_append, List.sum_singleton]

lemma sum_filter_range_eq (nX : ℕ) (rawA : List ℕ) (mRaw : ℕ)
    (hraw : ∀ i < mRaw, rawA.getD i 0 < nX) :
    ((List.range nX).map fun a => ((List.range mRaw).filter fun i => decide (rawA.getD i 0 = a)).length).sum =
      mRaw := by
  induction mRaw with
  | zero =>
    simp only [List.range_zero, List.filter_nil, List.length_nil]
    clear hraw
    induction nX with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp
  | succ m ih =>
    have hprev := ih (fun i hi => hraw i (by wr_omega))
    have hm_lt : rawA.getD m 0 < nX := hraw m (Nat.lt_succ_self m)
    have hstep : ∀ a,
        ((List.range (m + 1)).filter fun i => decide (rawA.getD i 0 = a)).length =
        ((List.range m).filter fun i => decide (rawA.getD i 0 = a)).length +
          if rawA.getD m 0 = a then 1 else 0 := fun a => by
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
      by_cases hma : rawA.getD m 0 = a
      · simp only [hma, decide_true, ↓reduceIte, List.length_singleton]
      · simp only [hma, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
    have hmap_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons x t iht => simp only [List.map_cons, List.sum_cons, iht]; wr_omega
    have hsum_ind : ∀ k, rawA.getD m 0 < k →
        ((List.range k).map fun a => if rawA.getD m 0 = a then 1 else 0).sum = 1 := by
      intro k hk
      induction k with
      | zero => wr_omega
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
        by_cases hmk : rawA.getD m 0 = k
        · have hz : ∀ j ∈ List.range k, (if rawA.getD m 0 = j then 1 else 0) = 0 := by
            intro j hj; rw [List.mem_range] at hj
            exact ite_eq_right_iff.mpr (fun h => by wr_omega)
          have hs0 : ((List.range k).map fun a => if rawA.getD m 0 = a then 1 else 0).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact hz j hj
          rw [hs0, ite_eq_left_iff.mpr (fun h => absurd hmk h)]; wr_omega
        · rw [ihk (by wr_omega), ite_eq_right_iff.mpr (fun h => absurd h hmk)]; wr_omega
    simp_rw [hstep]
    rw [hmap_add, hprev, hsum_ind nX hm_lt]

/-- Pass 1: counts occurrences of each first endpoint `a = rawA[i]` in `pCnt`. -/
wram_def refDedupCount (pRawA, mRaw, pCnt) {
  i := 0
  while i < mRaw {
    a := mem[pRawA + i]
    c := mem[pCnt + a]
    mem[pCnt + a] := c + 1
    i := i + 1
  }
  return 0
}

/-- Pass 2: computes prefix sums into `pHead[0..nX]` and resets `pCnt[a] := pHead[a]`. -/
wram_def refDedupPrefix (nX, pCnt, pHead) {
  acc := 0
  a := 0
  while a < nX {
    c := mem[pCnt + a]
    mem[pHead + a] := acc
    mem[pCnt + a] := acc
    acc := acc + c
    a := a + 1
  }
  mem[pHead + nX] := acc
  return acc
}

/-- Pass 3: scatters `rawB[i]` into bucket `pBuf[pos]` where `pos = pCnt[rawA[i]]++`. -/
wram_def refDedupScatter (pRawA, pRawB, mRaw, pCnt, pBuf) {
  i := 0
  while i < mRaw {
    a := mem[pRawA + i]
    b := mem[pRawB + i]
    pos := mem[pCnt + a]
    mem[pBuf + pos] := b
    mem[pCnt + a] := pos + 1
    i := i + 1
  }
  return 0
}

/-- Pass 4a: emits unique pairs `(a, b)` for `b ∈ pBuf[j0..j1)` using timestamp `pSeen[b]`. -/
wram_def refDedupEmitRow (a, pBuf, j0, j1, pSeen, pPairs, mOut) {
  out := mOut
  j := j0
  while j < j1 {
    b := mem[pBuf + j]
    s := mem[pSeen + b]
    if s == a {
      skip
    } else {
      mem[pSeen + b] := a
      mem[pPairs + 2 * out] := a
      mem[pPairs + 2 * out + 1] := b
      out := out + 1
    }
    j := j + 1
  }
  return out
}

/-- Pass 4b: sweeps `a = 0 .. nX - 1` calling `emitRowP`, returning final edge count `mOut`. -/
wram_def refDedupEmitAll (emitRowP : ℕ) (nX, pHead, pBuf, pSeen, pPairs) {
  mOut := 0
  a := 0
  while a < nX {
    j0 := mem[pHead + a]
    j1 := mem[pHead + a + 1]
    mOut := emitRowP(a, pBuf, j0, j1, pSeen, pPairs, mOut)
    a := a + 1
  }
  return mOut
}

/-- Top-level linear-time 1-pass bucket deduplicator: emits `Graph.encode G` at `pGOut`,
returning `G.m`. -/
wram_def refDedupGraph (fillP countP prefP scatP emitAllP : ℕ)
    (nX, pRawA, pRawB, mRaw, pCnt, pHead, pBuf, pSeen, pGOut) {
  _r := fillP(pCnt, nX, 0)
  _r := countP(pRawA, mRaw, pCnt)
  _r := prefP(nX, pCnt, pHead)
  _r := scatP(pRawA, pRawB, mRaw, pCnt, pBuf)
  _r := fillP(pSeen, nX, nX)
  mem[pGOut] := nX
  mOut := emitAllP(nX, pHead, pBuf, pSeen, pGOut + 2)
  mem[pGOut + 1] := mOut
  return mOut
}

private lemma block_pop_one_dd (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

private lemma block_pop_two_dd (p k : ℕ) (h : 2 ≤ k) :
    Assn.block p k = (⨆ ab : ℕ × ℕ, Assn.list p [ab.1, ab.2]) * Assn.block (p + 2) (k - 2) := by
  have h1 := block_pop_one_dd p k (by wr_omega)
  have h2 := block_pop_one_dd (p + 1) (k - 1) (by wr_omega)
  rw [h1, h2]
  have h3 : k - 1 - 1 = k - 2 := by wr_omega
  have h4 : p + 1 + 1 = p + 2 := by wr_omega
  rw [h3, h4]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  apply le_antisymm
  · rw [iSup_le_iff]; intro b; rw [iSup_le_iff]; intro a
    have hlist : Assn.list p [a] * Assn.list (p + 1) [b] = Assn.list p [a, b] := by
      have := Assn.list_append p [a] [b]
      simpa only [List.length_singleton, List.cons_append, List.nil_append] using this.symm
    rw [← mul_assoc, hlist]
    exact le_iSup (fun ab : ℕ × ℕ => Assn.list p [ab.1, ab.2] * Assn.block (p + 2) (k - 2)) (a, b)
  · rw [iSup_le_iff]; intro ab
    have hlist : Assn.list p [ab.1] * Assn.list (p + 1) [ab.2] = Assn.list p [ab.1, ab.2] := by
      have := Assn.list_append p [ab.1] [ab.2]
      simpa only [List.length_singleton, List.cons_append, List.nil_append] using this.symm
    rw [← hlist, mul_assoc]
    exact le_trans (le_iSup (fun a : ℕ => Assn.list p [a] * (Assn.list (p + 1) [ab.2] * Assn.block (p + 2) (k - 2))) ab.1)
      (le_iSup (fun b : ℕ => ⨆ a : ℕ, Assn.list p [a] * (Assn.list (p + 1) [b] * Assn.block (p + 2) (k - 2))) ab.2)

lemma list_eq_map_range_getD (l : List ℕ) :
    l = (List.range l.length).map fun a => l.getD a 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem _ 0 hi).symm

lemma dedupCountModel_sum (nX : ℕ) (rawA : List ℕ) (mRaw : ℕ)
    (hraw : ∀ i < mRaw, rawA.getD i 0 < nX) :
    (dedupCountModel rawA (List.replicate nX 0) mRaw).sum = mRaw := by
  wr_set cnt := dedupCountModel rawA (List.replicate nX 0) mRaw
  have hlen : cnt.length = nX := by rw [dedupCountModel_length, List.length_replicate]
  conv_lhs => rw [list_eq_map_range_getD cnt, hlen]
  have heq : ((List.range nX).map fun a => cnt.getD a 0) =
      (List.range nX).map fun a => ((List.range mRaw).filter fun i => decide (rawA.getD i 0 = a)).length := by
    apply List.map_congr_left
    intro a ha
    exact dedupCountModel_getD nX rawA mRaw a (List.mem_range.mp ha) hraw
  rw [heq]
  exact sum_filter_range_eq nX rawA mRaw hraw

lemma take_sum_mono (cnt : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (cnt.take a).sum ≤ (cnt.take b).sum := by
  have htake : cnt.take a = (cnt.take b).take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  conv_lhs => rw [htake]
  conv_rhs => rw [← List.take_append_drop a (cnt.take b), List.sum_append]
  wr_omega

lemma take_sum_le_sum (cnt : List ℕ) (a : ℕ) : (cnt.take a).sum ≤ cnt.sum := by
  conv_rhs => rw [← List.take_append_drop a cnt, List.sum_append]
  wr_omega

lemma filter_range_lt_of_mem (rawA : List ℕ) {k mRaw a : ℕ} (hk : k < mRaw) (ha : rawA.getD k 0 = a) :
    ((List.range k).filter fun i => decide (rawA.getD i 0 = a)).length <
      ((List.range mRaw).filter fun i => decide (rawA.getD i 0 = a)).length := by
  have hsub : List.range mRaw = List.range (k + 1) ++ (List.range mRaw).drop (k + 1) := by
    have h1 : (List.range mRaw).take (k + 1) = List.range (k + 1) := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro i hi _; simp
    conv_lhs => rw [← List.take_append_drop (k + 1) (List.range mRaw), h1]
  rw [hsub, List.filter_append, List.length_append, List.range_succ, List.filter_append,
      List.length_append, List.filter_cons, List.filter_nil]
  simp only [ha, decide_true, ↓reduceIte, List.length_singleton]
  wr_omega

/-! ## Specifications and Proofs for Passes 1–4 and `refDedupGraph` -/

/-- Spec for Pass 1 (`refDedupCount`). -/
structure RefDedupCountIn where
  nX : ℕ
  rawA : List ℕ

def refDedupCountSpec (ws : ℕ) : Spec RefDedupCountIn where
  pre := fun d args =>
    ⨆ (pRawA : ℕ) (pCnt : ℕ),
      ⌜args = [pRawA, d.rawA.length, pCnt] ∧
        (∀ i < d.rawA.length, d.rawA.getD i 0 < d.nX) ∧
        d.nX + d.rawA.length + 32 < 2 ^ ws⌝ *
      Assn.list pRawA d.rawA *
      Assn.list pCnt (List.replicate d.nX 0)
  post := fun d args r =>
    ⨆ (pRawA : ℕ) (pCnt : ℕ),
      ⌜args = [pRawA, d.rawA.length, pCnt] ∧ r = 0⌝ *
      Assn.list pRawA d.rawA *
      Assn.list pCnt (dedupCountModel d.rawA (List.replicate d.nX 0) d.rawA.length)

theorem refDedupCount_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refDedupCount) :
    Meets ws prog f ((refDedupCountSpec ws).withCost fun d _ => 35 * d.rawA.length + 25) := by
  sep_enter d with hraw hws
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pRawA, d.rawA.length, pCnt, st.1, st.2.1, st.2.2],
      st.1 ≤ d.rawA.length,
      35 * (d.rawA.length - st.1) + 12,
      [Assn.list pRawA d.rawA,
       Assn.list pCnt (dedupCountModel d.rawA (List.replicate d.nX 0) st.1)]⟩ : SInv))
    (fun st => d.rawA.length - st.1)
    from (0, 0, 0) with ⟨k, a0, c0⟩
  · have hk_lt : k < d.rawA.length := by wr_omega
    wr_set cur := dedupCountModel d.rawA (List.replicate d.nX 0) k
    have hcur_len : cur.length = d.nX := by rw [dedupCountModel_length, List.length_replicate]
    have ha_lt : d.rawA.getD k 0 < d.nX := hraw k hk_lt
    have ha_eq : d.rawA[k]'hk_lt = d.rawA.getD k 0 := (List.getD_eq_getElem _ 0 hk_lt).symm
    have hc_le : cur.getD (d.rawA.getD k 0) 0 ≤ k := by
      rw [dedupCountModel_getD d.nX d.rawA k _ ha_lt (fun i hi => hraw i (by wr_omega))]
      exact le_trans (List.length_filter_le _ _) (by simp)
    have hcur_eq : cur[d.rawA[k]'hk_lt]'(by wr_omega) = cur.getD (d.rawA.getD k 0) 0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega), ha_eq]
    have hc1_ws : cur[d.rawA[k]'hk_lt]'(by wr_omega) + 1 < 2 ^ ws := by wr_omega
    sep_step -- a := mem[pRawA + i]
    subst a
    sep_step -- c := mem[pCnt + a]
    subst c
    sep_step -- mem[pCnt + a] := c + 1
    sep_step -- i := i + 1
    have hnext : cur.set (d.rawA[k]'hk_lt) (cur[d.rawA[k]'hk_lt]'(by wr_omega) + 1) =
        dedupCountModel d.rawA (List.replicate d.nX 0) (k + 1) := by
      dsimp only [dedupCountModel]
      rw [hcur_eq, ha_eq]
    rw [hnext]
  · have hkeq : k = d.rawA.length := by wr_omega
    subst hkeq
    sep_step -- return 0

/-- Spec for Pass 2 (`refDedupPrefix`). -/
def refDedupPrefixSpec (ws : ℕ) : Spec (List ℕ) where
  pre := fun cnt args =>
    ⨆ (pCnt : ℕ) (pHead : ℕ),
      ⌜args = [cnt.length, pCnt, pHead] ∧
        cnt.length + cnt.sum + 32 < 2 ^ ws⌝ *
      Assn.list pCnt cnt *
      Assn.block pHead (cnt.length + 1)
  post := fun cnt args acc =>
    ⨆ (pCnt : ℕ) (pHead : ℕ),
      ⌜args = [cnt.length, pCnt, pHead] ∧ acc = cnt.sum⌝ *
      Assn.list pCnt ((dedupHeadList cnt).take cnt.length) *
      Assn.list pHead (dedupHeadList cnt)

theorem refDedupPrefix_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refDedupPrefix) :
    Meets ws prog f ((refDedupPrefixSpec ws).withCost fun cnt _ => 40 * cnt.length + 35) := by
  sep_enter cnt with hws
  sep_apply (show Assn.block pHead (cnt.length + 1) =
    ⨆ initH : List ℕ, ⌜initH.length = cnt.length + 1⌝ * Assn.list pHead initH from rfl)
  sep_words
  have hpH_end : pHead + (cnt.length + 1) ≤ 2 ^ ws := by
    have := ‹initH ≠ [] → pHead + initH.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  sep_apply (Assn.list_le_block (a := pHead) ‹initH.length = cnt.length + 1›)
  sep_apply (show Assn.block pHead (cnt.length + 1) =
    Assn.list pHead ((List.range 0).map fun j => (cnt.take j).sum) *
    Assn.block (pHead + 0) (cnt.length + 1 - 0) from by simp)
  sep_step -- acc := 0
  sep_step -- a := 0
  sep_while (fun st : ℕ × ℕ =>
    let a := st.1
    let pref := (List.range a).map fun j => (cnt.take j).sum
    (⟨[cnt.length, pCnt, pHead, (cnt.take a).sum, a, st.2],
      a ≤ cnt.length,
      40 * (cnt.length - a) + 20,
      [Assn.list pCnt (pref ++ cnt.drop a),
       Assn.list pHead pref,
       Assn.block (pHead + a) (cnt.length + 1 - a)]⟩ : SInv))
    (fun st => cnt.length - st.1)
    from (0, 0) with ⟨a, c0⟩
  · have ha_lt : a < cnt.length := by wr_omega
    wr_set pref := (List.range a).map fun j => (cnt.take j).sum
    have hpref_len : pref.length = a := by simp [pref]
    have hcur_len : (pref ++ cnt.drop a).length = cnt.length := by simp [hpref_len]; wr_omega
    have hget : (pref ++ cnt.drop a)[a]'(by wr_omega) = cnt[a]'ha_lt := by
      rw [List.getElem_append_right (by wr_omega)]
      simp [hpref_len]
    have hsum_next : (cnt.take a).sum + cnt[a]'ha_lt = (cnt.take (a + 1)).sum :=
      (dedupHeadList_succ cnt ha_lt).symm
    have hsum_ws : (cnt.take a).sum + cnt[a]'ha_lt < 2 ^ ws := by
      rw [hsum_next]; exact lt_of_le_of_lt (take_sum_le_sum cnt (a + 1)) (by wr_omega)
    sep_apply (block_pop_one_dd (pHead + a) (cnt.length + 1 - a) (by wr_omega))
    sep_step -- c := mem[pCnt + a]
    subst c
    sep_step -- mem[pHead + a] := acc
    sep_step -- mem[pCnt + a] := acc
    sep_step -- acc := acc + c
    subst acc
    have hpref_next : pref ++ [(cnt.take a).sum] = (List.range (a + 1)).map fun j => (cnt.take j).sum := by
      simp [pref, List.range_succ]
    have hhead_merge : Assn.list pHead pref * Assn.list (pHead + a) [(cnt.take a).sum] =
        Assn.list pHead ((List.range (a + 1)).map fun j => (cnt.take j).sum) := by
      rw [← hpref_next, Assn.list_append, hpref_len]
    have hcnt_next : (pref ++ cnt.drop a).set a (cnt.take a).sum =
        ((List.range (a + 1)).map fun j => (cnt.take j).sum) ++ cnt.drop (a + 1) := by
      rw [List.set_append, ite_eq_right_iff.mpr (fun h => by wr_omega), hpref_len, Nat.sub_self,
          List.drop_eq_getElem_cons ha_lt, List.set_cons_zero, ← hpref_next, List.append_assoc,
          List.singleton_append]
    sep_apply hhead_merge
    rw [hcnt_next]
    have hpa1 : pHead + a + 1 = pHead + (a + 1) := by wr_omega
    have hrem : cnt.length + 1 - a - 1 = cnt.length + 1 - (a + 1) := by wr_omega
    rw [hpa1, hrem, hget, hsum_next]
    sep_step -- a := a + 1
  · have ha_eq : a = cnt.length := by wr_omega
    subst ha_eq
    sep_apply (block_pop_one_dd (pHead + cnt.length) (cnt.length + 1 - cnt.length) (by wr_omega))
    sep_step -- mem[pHead + nX] := acc
    have htake_full : cnt.take cnt.length = cnt := List.take_length
    have hdrop_full : cnt.drop cnt.length = [] := List.drop_length
    have hhead_full : Assn.list pHead ((List.range cnt.length).map fun j => (cnt.take j).sum) *
        Assn.list (pHead + cnt.length) [(cnt.take cnt.length).sum] = Assn.list pHead (dedupHeadList cnt) := by
      unfold dedupHeadList
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, Assn.list_append]
      simp
    have hcnt_full : ((List.range cnt.length).map fun j => (cnt.take j).sum) ++ cnt.drop cnt.length =
        (dedupHeadList cnt).take cnt.length := by
      rw [hdrop_full, List.append_nil]
      unfold dedupHeadList
      rw [List.range_succ, List.map_append, List.take_left' (by simp)]
    sep_apply hhead_full
    rw [hcnt_full, htake_full]
    have h0 : cnt.length + 1 - cnt.length - 1 = 0 := by wr_omega
    rw [h0]; simp only [Assn.block_zero]
    sep_step -- return acc

/-- Bucket-membership invariant for Pass 3 (`refDedupScatter`). -/
def DedupScatterInv (nX : ℕ) (rawA rawB cnt curCnt buf : List ℕ) (k : ℕ) : Prop :=
  let head := dedupHeadList cnt
  curCnt.length = nX ∧
  buf.length = rawA.length ∧
  (∀ a < nX, curCnt.getD a 0 = head.getD a 0 + ((List.range k).filter fun i => decide (rawA.getD i 0 = a)).length) ∧
  (∀ a < nX, ∀ b,
    (∃ j, head.getD a 0 ≤ j ∧ j < curCnt.getD a 0 ∧ buf.getD j 0 = b) ↔
    (∃ i < k, rawA.getD i 0 = a ∧ rawB.getD i 0 = b))

structure RefDedupScatterIn where
  nX : ℕ
  rawA : List ℕ
  rawB : List ℕ
  cnt : List ℕ
  buf0 : List ℕ

def refDedupScatterSpec (ws : ℕ) : Spec RefDedupScatterIn where
  pre := fun d args =>
    ⨆ (pRawA : ℕ) (pRawB : ℕ) (pCnt : ℕ) (pBuf : ℕ),
      ⌜args = [pRawA, pRawB, d.rawA.length, pCnt, pBuf] ∧
        d.rawB.length = d.rawA.length ∧
        d.cnt = dedupCountModel d.rawA (List.replicate d.nX 0) d.rawA.length ∧
        d.buf0.length = d.rawA.length ∧
        (∀ i < d.rawA.length, d.rawA.getD i 0 < d.nX) ∧
        d.nX + d.rawA.length + 32 < 2 ^ ws⌝ *
      Assn.list pRawA d.rawA *
      Assn.list pRawB d.rawB *
      Assn.list pCnt ((dedupHeadList d.cnt).take d.nX) *
      Assn.list pBuf d.buf0
  post := fun d args r =>
    ⨆ (pRawA : ℕ) (pRawB : ℕ) (pCnt : ℕ) (pBuf : ℕ) (curCntF : List ℕ) (bufF : List ℕ),
      let head := dedupHeadList d.cnt
      ⌜args = [pRawA, pRawB, d.rawA.length, pCnt, pBuf] ∧ r = 0 ∧
        curCntF.length = d.nX ∧ bufF.length = d.rawA.length ∧
        (∀ a < d.nX, ∀ b,
          (∃ j, head.getD a 0 ≤ j ∧ j < head.getD (a + 1) 0 ∧ bufF.getD j 0 = b) ↔
          (∃ i < d.rawA.length, d.rawA.getD i 0 = a ∧ d.rawB.getD i 0 = b))⌝ *
      Assn.list pRawA d.rawA *
      Assn.list pRawB d.rawB *
      Assn.list pCnt curCntF *
      Assn.list pBuf bufF

theorem refDedupScatter_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refDedupScatter) :
    Meets ws prog f ((refDedupScatterSpec ws).withCost fun d _ => 45 * d.rawA.length + 25) := by
  sep_enter d with hrawB hcnt_eq hbuf0 hraw hws
  sep_words
  have hcnt_len : d.cnt.length = d.nX := by rw [hcnt_eq, dedupCountModel_length, List.length_replicate]
  have hcnt_sum : d.cnt.sum = d.rawA.length := by rw [hcnt_eq]; exact dedupCountModel_sum d.nX d.rawA d.rawA.length hraw
  have hhead_len : (dedupHeadList d.cnt).length = d.nX + 1 := by rw [dedupHeadList_length, hcnt_len]
  have hhead_get : ∀ a ≤ d.nX, (dedupHeadList d.cnt).getD a 0 = (d.cnt.take a).sum := fun a ha => by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), dedupHeadList_getElem d.cnt (by wr_omega)]
  have hinv0 : DedupScatterInv d.nX d.rawA d.rawB d.cnt ((dedupHeadList d.cnt).take d.nX) d.buf0 0 := by
    refine ⟨by simp [hhead_len], hbuf0, ?_, ?_⟩
    · intro a ha
      rw [List.getD_eq_getElem _ 0 (by simp [hhead_len]; wr_omega), List.getElem_take,
          List.getD_eq_getElem _ 0 (by wr_omega)]
      simp
    · intro a ha b
      have h1 : (dedupHeadList d.cnt).getD a 0 = ((dedupHeadList d.cnt).take d.nX).getD a 0 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by simp [hhead_len]; wr_omega),
            List.getElem_take]
      rw [← h1]
      constructor
      · rintro ⟨j, h2, h3, _⟩; wr_omega
      · rintro ⟨i, hi, _⟩; wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pRawA, pRawB, d.rawA.length, pCnt, pBuf, st.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      st.1 ≤ d.rawA.length ∧ DedupScatterInv d.nX d.rawA d.rawB d.cnt st.2.1 st.2.2.1 st.1,
      45 * (d.rawA.length - st.1) + 12,
      [Assn.list pRawA d.rawA, Assn.list pRawB d.rawB,
       Assn.list pCnt st.2.1, Assn.list pBuf st.2.2.1]⟩ : SInv))
    (fun st => d.rawA.length - st.1)
    from (0, (dedupHeadList d.cnt).take d.nX, d.buf0, 0, 0, 0) with ⟨k, curCnt, buf, a0, b0, pos0⟩
  · rcases hinv_1 with ⟨hclen, hblen, hcc, hmem⟩
    have hk_lt : k < d.rawA.length := by wr_omega
    wr_set ak := d.rawA[k]'hk_lt
    wr_set bk := d.rawB[k]'(by wr_omega)
    have hak_eq : ak = d.rawA.getD k 0 := (List.getD_eq_getElem _ 0 hk_lt).symm
    have hbk_eq : bk = d.rawB.getD k 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hak_lt : ak < d.nX := by rw [hak_eq]; exact hraw k hk_lt
    wr_set pos := curCnt[ak]'(by wr_omega)
    have hpos_eq : pos = curCnt.getD ak 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hcnt_ak : d.cnt[ak]'(by wr_omega) = ((List.range d.rawA.length).filter fun i => decide (d.rawA.getD i 0 = ak)).length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega), hcnt_eq]
      exact dedupCountModel_getD d.nX d.rawA d.rawA.length ak hak_lt hraw
    have hfilt_lt : ((List.range k).filter fun i => decide (d.rawA.getD i 0 = ak)).length < d.cnt[ak]'(by wr_omega) := by
      rw [hcnt_ak]; exact filter_range_lt_of_mem d.rawA hk_lt hak_eq.symm
    have hpos_ge : (dedupHeadList d.cnt).getD ak 0 ≤ pos := by rw [hpos_eq, hcc ak hak_lt]; wr_omega
    have hpos_lt_next : pos < (dedupHeadList d.cnt).getD (ak + 1) 0 := by
      rw [hpos_eq, hcc ak hak_lt, hhead_get ak (by wr_omega), hhead_get (ak + 1) (by wr_omega),
          dedupHeadList_succ d.cnt (by wr_omega)]
      wr_omega
    have hpos_lt_m : pos < d.rawA.length := by
      have hle : (dedupHeadList d.cnt).getD (ak + 1) 0 ≤ d.rawA.length := by
        rw [hhead_get (ak + 1) (by wr_omega), ← hcnt_sum]; exact take_sum_le_sum d.cnt (ak + 1)
      wr_omega
    have hpos_buf : curCnt[d.rawA[k]'hk_lt]'(by wr_omega) < buf.length := by rw [hblen]; exact hpos_lt_m
    have hpos1_ws : pos + 1 < 2 ^ ws := by wr_omega
    sep_step -- a := mem[pRawA + i]
    subst a
    sep_step -- b := mem[pRawB + i]
    subst b
    sep_step -- pos := mem[pCnt + a]
    subst pos_1
    sep_step -- mem[pBuf + pos] := b
    sep_step -- mem[pCnt + a] := pos + 1
    sep_step -- i := i + 1
    have hinv' : DedupScatterInv d.nX d.rawA d.rawB d.cnt (curCnt.set ak (pos + 1)) (buf.set pos bk) (k + 1) := by
      refine ⟨by simp [hclen], by simp [hblen], ?_, ?_⟩
      · intro a ha
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
        by_cases heq : ak = a
        · subst heq
          rw [List.getD_eq_getElem _ 0 (by simp [hclen]; exact ha), List.getElem_set_self]
          have h1 := hcc ak ha
          rw [← hpos_eq] at h1
          rw [← hak_eq]; simp only [decide_true, ↓reduceIte, List.length_singleton]; wr_omega
        · rw [List.getD_eq_getElem _ 0 (by simp [hclen]; exact ha), List.getElem_set_ne heq,
              ← List.getD_eq_getElem _ 0 (by wr_omega), hcc a ha]
          rw [← hak_eq]; simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      · intro a ha b
        have hcc_a_le : curCnt.getD a 0 ≤ (dedupHeadList d.cnt).getD (a + 1) 0 := by
          rw [hcc a ha, hhead_get a (by wr_omega), hhead_get (a + 1) (by wr_omega),
              dedupHeadList_succ d.cnt (by wr_omega)]
          have hcnt_a : d.cnt[a]'(by wr_omega) =
              ((List.range d.rawA.length).filter fun i => decide (d.rawA.getD i 0 = a)).length := by
            rw [← List.getD_eq_getElem _ 0 (by wr_omega), hcnt_eq]
            exact dedupCountModel_getD d.nX d.rawA d.rawA.length a ha hraw
          rw [hcnt_a]
          have hsub : List.range d.rawA.length = List.range k ++ (List.range d.rawA.length).drop k := by
            have h1 : (List.range d.rawA.length).take k = List.range k := by
              apply List.ext_getElem <;> simp; wr_omega
            conv_lhs => rw [← List.take_append_drop k (List.range d.rawA.length), h1]
          rw [hsub, List.filter_append, List.length_append]; wr_omega
        by_cases heq : ak = a
        · subst heq
          have hcc' : (curCnt.set ak (pos + 1)).getD ak 0 = pos + 1 := by
            rw [List.getD_eq_getElem _ 0 (by simp [hclen]; exact ha), List.getElem_set_self]
          rw [hcc']
          constructor
          · rintro ⟨j, hj1, hj2, hbj⟩
            by_cases hjp : j = pos
            · subst hjp
              rw [List.getD_eq_getElem _ 0 (by simp [hblen]; wr_omega), List.getElem_set_self] at hbj
              exact ⟨k, by wr_omega, hak_eq.symm, hbk_eq.symm.trans hbj⟩
            · have hjl : j < curCnt.getD ak 0 := by wr_omega
              rw [List.getD_eq_getElem _ 0 (by simp [hblen]; wr_omega), List.getElem_set_ne (Ne.symm hjp),
                  ← List.getD_eq_getElem _ 0 (by wr_omega)] at hbj
              obtain ⟨i, hi, h1, h2⟩ := (hmem ak ha b).mp ⟨j, hj1, hjl, hbj⟩
              exact ⟨i, by wr_omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            by_cases hik : i = k
            · subst hik
              refine ⟨pos, hpos_ge, by wr_omega, ?_⟩
              rw [List.getD_eq_getElem _ 0 (by simp [hblen]; wr_omega), List.getElem_set_self, hbk_eq, h2]
            · obtain ⟨j, hj1, hj2, hbj⟩ := (hmem ak ha b).mpr ⟨i, by wr_omega, h1, h2⟩
              have hne : pos ≠ j := by wr_omega
              refine ⟨j, hj1, by wr_omega, ?_⟩
              rw [List.getD_eq_getElem _ 0 (by simp [hblen]; wr_omega), List.getElem_set_ne hne,
                  ← List.getD_eq_getElem _ 0 (by wr_omega)]
              exact hbj
        · have hcc' : (curCnt.set ak (pos + 1)).getD a 0 = curCnt.getD a 0 := by
            rw [List.getD_eq_getElem _ 0 (by simp [hclen]; exact ha), List.getElem_set_ne heq,
                ← List.getD_eq_getElem _ 0 (by wr_omega)]
          rw [hcc']
          have hdisj : ∀ j, (dedupHeadList d.cnt).getD a 0 ≤ j → j < curCnt.getD a 0 → pos ≠ j := by
            intro j hj1 hj2
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · have hle := take_sum_mono d.cnt (show ak + 1 ≤ a by wr_omega)
              rw [← hhead_get (ak + 1) (by wr_omega), ← hhead_get a (by wr_omega)] at hle; wr_omega
            · have hle := take_sum_mono d.cnt (show a + 1 ≤ ak by wr_omega)
              rw [← hhead_get (a + 1) (by wr_omega), ← hhead_get ak (by wr_omega)] at hle; wr_omega
          have hbuf_eq : ∀ j, (dedupHeadList d.cnt).getD a 0 ≤ j → j < curCnt.getD a 0 →
              (buf.set pos bk).getD j 0 = buf.getD j 0 := fun j hj1 hj2 => by
            have hj_m : j < d.rawA.length := by
              have hle : (dedupHeadList d.cnt).getD (a + 1) 0 ≤ d.rawA.length := by
                rw [hhead_get (a + 1) (by wr_omega), ← hcnt_sum]; exact take_sum_le_sum d.cnt (a + 1)
              wr_omega
            rw [List.getD_eq_getElem _ 0 (by simp [hblen]; wr_omega), List.getElem_set_ne (hdisj j hj1 hj2),
                ← List.getD_eq_getElem _ 0 (by wr_omega)]
          constructor
          · rintro ⟨j, hj1, hj2, hbj⟩
            rw [hbuf_eq j hj1 hj2] at hbj
            obtain ⟨i, hi, h1, h2⟩ := (hmem a ha b).mp ⟨j, hj1, hj2, hbj⟩
            exact ⟨i, by wr_omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            have hik : i ≠ k := fun h => heq (by rw [hak_eq, ← h, h1])
            obtain ⟨j, hj1, hj2, hbj⟩ := (hmem a ha b).mpr ⟨i, by wr_omega, h1, h2⟩
            exact ⟨j, hj1, hj2, by rw [hbuf_eq j hj1 hj2]; exact hbj⟩
    exact hinv'
  · rcases hinv_1 with ⟨hclen, hblen, hcc, hmem⟩
    have hkeq : k = d.rawA.length := by wr_omega
    subst hkeq
    have hmem_final : ∀ a < d.nX, ∀ b,
        (∃ j, (dedupHeadList d.cnt).getD a 0 ≤ j ∧ j < (dedupHeadList d.cnt).getD (a + 1) 0 ∧ buf.getD j 0 = b) ↔
        (∃ i < d.rawA.length, d.rawA.getD i 0 = a ∧ d.rawB.getD i 0 = b) := by
      intro a ha b
      have hcc_full : curCnt.getD a 0 = (dedupHeadList d.cnt).getD (a + 1) 0 := by
        rw [hcc a ha, hhead_get a (by wr_omega), hhead_get (a + 1) (by wr_omega),
            dedupHeadList_succ d.cnt (by wr_omega)]
        have : d.cnt[a]'(by wr_omega) = ((List.range d.rawA.length).filter fun i => decide (d.rawA.getD i 0 = a)).length := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), hcnt_eq]
          exact dedupCountModel_getD d.nX d.rawA d.rawA.length a ha hraw
        wr_omega
      rw [← hcc_full]; exact hmem a ha b
    sep_step -- return 0

/-- Row-emission invariant for Pass 4a (`refDedupEmitRow`). -/
def DedupEmitRowInv (nX a j0 : ℕ) (buf seen : List ℕ) (j : ℕ) (em : List (ℕ × ℕ)) : Prop :=
  em.length ≤ j - j0 ∧
  em.Nodup ∧
  (∀ p ∈ em, p.1 = a ∧ a < p.2 ∧ p.2 < nX) ∧
  (∀ b, (a, b) ∈ em ↔ ∃ r, j0 ≤ r ∧ r < j ∧ buf.getD r 0 = b) ∧
  seen.length = nX ∧
  (∀ b < nX, seen.getD b nX = a ↔ ∃ r, j0 ≤ r ∧ r < j ∧ buf.getD r 0 = b) ∧
  (∀ b < nX, seen.getD b nX ≤ a ∨ seen.getD b nX = nX)

structure RefDedupEmitRowIn where
  nX : ℕ
  a : ℕ
  j0 : ℕ
  j1 : ℕ
  mOut : ℕ
  capPairs : ℕ
  buf : List ℕ
  seen0 : List ℕ

def refDedupEmitRowSpec (ws : ℕ) : Spec RefDedupEmitRowIn where
  pre := fun d args =>
    ⨆ (pBuf : ℕ) (pSeen : ℕ) (pPairs : ℕ),
      ⌜args = [d.a, pBuf, d.j0, d.j1, pSeen, pPairs, d.mOut] ∧
        d.a < d.nX ∧ d.j0 ≤ d.j1 ∧ d.j1 ≤ d.buf.length ∧
        d.seen0.length = d.nX ∧
        (∀ b < d.nX, d.seen0.getD b d.nX < d.a ∨ d.seen0.getD b d.nX = d.nX) ∧
        (∀ r, d.j0 ≤ r → r < d.j1 → d.a < d.buf.getD r 0 ∧ d.buf.getD r 0 < d.nX) ∧
        d.mOut + (d.j1 - d.j0) ≤ d.capPairs ∧
        d.nX + 2 * d.capPairs + d.buf.length + 32 < 2 ^ ws ∧
        pPairs + 2 * d.capPairs ≤ 2 ^ ws⌝ *
      Assn.list pBuf d.buf *
      Assn.list pSeen d.seen0 *
      Assn.block (pPairs + 2 * d.mOut) (2 * (d.capPairs - d.mOut))
  post := fun d args mOutF =>
    ⨆ (pBuf : ℕ) (pSeen : ℕ) (pPairs : ℕ) (seenF : List ℕ) (em : List (ℕ × ℕ)),
      ⌜args = [d.a, pBuf, d.j0, d.j1, pSeen, pPairs, d.mOut] ∧
        mOutF = d.mOut + em.length ∧
        DedupEmitRowInv d.nX d.a d.j0 d.buf seenF d.j1 em⌝ *
      Assn.list pBuf d.buf *
      Assn.list pSeen seenF *
      Assn.list (pPairs + 2 * d.mOut) (dedupFlatPairs em) *
      Assn.block (pPairs + 2 * (d.mOut + em.length)) (2 * (d.capPairs - (d.mOut + em.length)))

theorem refDedupEmitRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refDedupEmitRow) :
    Meets ws prog f ((refDedupEmitRowSpec ws).withCost fun d _ => 65 * (d.j1 - d.j0) + 25) := by
  sep_enter d with ha hj01 hj1len hseenlen hseen_lt hbuf_rng hm_cap hws hpP_end
  sep_words
  have hinv0 : DedupEmitRowInv d.nX d.a d.j0 d.buf d.seen0 d.j0 [] := by
    refine ⟨by simp, List.nodup_nil, by simp, ?_, hseenlen, ?_, ?_⟩
    · intro b; simp; intro r h1 h2; wr_omega
    · intro b hb; constructor
      · intro h; rcases hseen_lt b hb with hlt | heq <;> wr_omega
      · rintro ⟨r, h1, h2, _⟩; wr_omega
    · intro b hb; rcases hseen_lt b hb with hlt | heq
      · exact Or.inl (by wr_omega)
      · exact Or.inr heq
  sep_apply (show Assn.block (pPairs + 2 * d.mOut) (2 * (d.capPairs - d.mOut)) =
    Assn.list (pPairs + 2 * d.mOut) (dedupFlatPairs []) *
    Assn.block (pPairs + 2 * (d.mOut + ([] : List (ℕ × ℕ)).length)) (2 * (d.capPairs - (d.mOut + ([] : List (ℕ × ℕ)).length))) from by simp [dedupFlatPairs])
  sep_step -- out := mOut
  sep_step -- j := j0
  sep_while (fun st : ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ =>
    let j := st.1
    let seen := st.2.1
    let em := st.2.2.1
    (⟨[d.a, pBuf, d.j0, d.j1, pSeen, pPairs, d.mOut, d.mOut + em.length, j, st.2.2.2.1, st.2.2.2.2],
      d.j0 ≤ j ∧ j ≤ d.j1 ∧ DedupEmitRowInv d.nX d.a d.j0 d.buf seen j em,
      65 * (d.j1 - j) + 12,
      [Assn.list pBuf d.buf,
       Assn.list pSeen seen,
       Assn.list (pPairs + 2 * d.mOut) (dedupFlatPairs em),
       Assn.block (pPairs + 2 * (d.mOut + em.length)) (2 * (d.capPairs - (d.mOut + em.length)))]⟩ : SInv))
    (fun st => d.j1 - st.1)
    from (d.j0, d.seen0, [], 0, 0) with ⟨j, seen, em, b0, s0⟩
  · have hj_ge : d.j0 ≤ j := hinv
    have hj_le : j ≤ d.j1 := hinv_1
    rcases hinv_2 with ⟨hem_len, hem_nd, hem_prop, hem_iff, hslen, hs_iff, hs_le⟩
    have hj_lt : j < d.j1 := by wr_omega
    wr_set bj := d.buf[j]'(by wr_omega)
    have hbj_eq : bj = d.buf.getD j 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hbj_rng := hbuf_rng j hj_ge hj_lt
    have hbj_lt : bj < d.nX := by rw [hbj_eq]; exact hbj_rng.2
    have hbj_gt : d.a < bj := by rw [hbj_eq]; exact hbj_rng.1
    wr_set sj := seen[bj]'(by wr_omega)
    have hsj_eq : sj = seen.getD bj d.nX := (List.getD_eq_getElem _ d.nX (by wr_omega)).symm
    sep_step -- b := mem[pBuf + j]
    subst b
    sep_step -- s := mem[pSeen + b]
    subst s
    sep_step -- if s == a
    · -- s = a: already seen!
      have heq_a : seen.getD bj d.nX = d.a := by rw [← hsj_eq]; exact hcond_1
      have hex_prev : ∃ r, d.j0 ≤ r ∧ r < j ∧ d.buf.getD r 0 = bj := (hs_iff bj hbj_lt).mp heq_a
      sep_step -- skip
      sep_step -- j := j + 1
      have hinv' : DedupEmitRowInv d.nX d.a d.j0 d.buf seen (j + 1) em := by
        refine ⟨by wr_omega, hem_nd, hem_prop, fun b => ?_, hslen, fun b hb => ?_, hs_le⟩
        · rw [hem_iff b]; constructor
          · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, h1, by wr_omega, h3⟩
          · rintro ⟨r, h1, h2, h3⟩
            by_cases hrj : r = j
            · subst hrj; rw [← hbj_eq] at h3; subst h3; exact hex_prev
            · exact ⟨r, h1, by wr_omega, h3⟩
        · rw [hs_iff b hb]; constructor
          · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, h1, by wr_omega, h3⟩
          · rintro ⟨r, h1, h2, h3⟩
            by_cases hrj : r = j
            · subst hrj; rw [← hbj_eq] at h3; subst h3; exact hex_prev
            · exact ⟨r, h1, by wr_omega, h3⟩
      exact hinv'
    · -- s ≠ a: emit (a, bj)
      have hne_a : seen.getD bj d.nX ≠ d.a := by rw [← hsj_eq]; exact hcond_1
      have hnot_prev : ¬ ∃ r, d.j0 ≤ r ∧ r < j ∧ d.buf.getD r 0 = bj := fun h =>
        hne_a ((hs_iff bj hbj_lt).mpr h)
      have hnot_mem : (d.a, bj) ∉ em := fun h => hnot_prev ((hem_iff bj).mp h)
      have hrem_ge2 : 2 ≤ 2 * (d.capPairs - (d.mOut + em.length)) := by wr_omega
      have h2out_ws : 2 * (d.mOut + em.length) < 2 ^ ws := by wr_omega
      have hpair0_ws : pPairs + 2 * (d.mOut + em.length) < 2 ^ ws := by wr_omega
      have hpair1_ws : pPairs + 2 * (d.mOut + em.length) + 1 < 2 ^ ws := by wr_omega
      sep_apply (block_pop_one_dd (pPairs + 2 * (d.mOut + em.length)) (2 * (d.capPairs - (d.mOut + em.length))) (by wr_omega))
      sep_apply (block_pop_one_dd (pPairs + 2 * (d.mOut + em.length) + 1) (2 * (d.capPairs - (d.mOut + em.length)) - 1) (by wr_omega))
      sep_step -- seq_assoc
      sep_step -- mem[pSeen + b] := a
      sep_step -- seq_assoc
      sep_step -- mem[pPairs + 2 * out] := a
      sep_step -- seq_assoc
      sep_step -- mem[pPairs + 2 * out + 1] := b
      sep_step -- out := out + 1
      subst out
      wr_set em' := em ++ [(d.a, bj)]
      wr_set seen' := seen.set bj d.a
      have hlist_merge : Assn.list (pPairs + 2 * d.mOut) (dedupFlatPairs em) *
          Assn.list (pPairs + 2 * (d.mOut + em.length)) [d.a] *
          Assn.list (pPairs + 2 * (d.mOut + em.length) + 1) [bj] =
          Assn.list (pPairs + 2 * d.mOut) (dedupFlatPairs em') := by
        have hpair : Assn.list (pPairs + 2 * (d.mOut + em.length)) [d.a] *
            Assn.list (pPairs + 2 * (d.mOut + em.length) + 1) [bj] =
            Assn.list (pPairs + 2 * (d.mOut + em.length)) [d.a, bj] := by
          have := Assn.list_append (pPairs + 2 * (d.mOut + em.length)) [d.a] [bj]
          simpa only [List.length_singleton, List.cons_append, List.nil_append] using this.symm
        rw [mul_assoc, hpair]
        simp only [em', dedupFlatPairs_append, dedupFlatPairs_singleton, Assn.list_append, dedupFlatPairs_length]
        congr 2; wr_omega
      sep_apply hlist_merge
      have haddr_next : pPairs + 2 * (d.mOut + em.length) + 1 + 1 = pPairs + 2 * (d.mOut + em'.length) := by
        simp only [em', List.length_append, List.length_singleton]; wr_omega
      have hrem_next : 2 * (d.capPairs - (d.mOut + em.length)) - 1 - 1 = 2 * (d.capPairs - (d.mOut + em'.length)) := by
        simp only [em', List.length_append, List.length_singleton]; wr_omega
      have hout_next : d.mOut + em.length + 1 = d.mOut + em'.length := by
        simp only [em', List.length_append, List.length_singleton]; wr_omega
      rw [haddr_next, hrem_next, hout_next]
      have hinv' : DedupEmitRowInv d.nX d.a d.j0 d.buf seen' (j + 1) em' := by
        refine ⟨by simp only [em', List.length_append, List.length_singleton]; wr_omega,
          List.nodup_append.mpr ⟨hem_nd, List.nodup_singleton _, fun x hx y hy heq => by
            simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hnot_mem hx⟩,
          fun p hp => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hem_prop p hp1
            · simp only [List.mem_singleton] at hp2; subst hp2; exact ⟨rfl, hbj_gt, hbj_lt⟩,
          fun b => by
            simp only [em', List.mem_append, List.mem_singleton, Prod.mk.injEq, true_and, hem_iff]
            constructor
            · rintro (⟨r, h1, h2, h3⟩ | rfl)
              · exact ⟨r, h1, by wr_omega, h3⟩
              · exact ⟨j, hj_ge, by wr_omega, hbj_eq.symm⟩
            · rintro ⟨r, h1, h2, h3⟩
              by_cases hrj : r = j
              · subst hrj; exact Or.inr (h3.symm.trans hbj_eq.symm)
              · exact Or.inl ⟨r, h1, by wr_omega, h3⟩,
          by simp [seen', hslen],
          fun b hb => by
            by_cases hbb : b = bj
            · subst hbb
              rw [List.getD_eq_getElem _ d.nX (by simp [seen', hslen]; exact hb), List.getElem_set_self]
              exact ⟨fun _ => ⟨j, hj_ge, by wr_omega, hbj_eq.symm⟩, fun _ => rfl⟩
            · rw [List.getD_eq_getElem _ d.nX (by simp [seen', hslen]; exact hb),
                  List.getElem_set_ne (Ne.symm hbb), ← List.getD_eq_getElem _ d.nX (by wr_omega), hs_iff b hb]
              constructor
              · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, h1, by wr_omega, h3⟩
              · rintro ⟨r, h1, h2, h3⟩
                have hrj : r ≠ j := fun h => hbb (by rw [← h3, h, hbj_eq])
                exact ⟨r, h1, by wr_omega, h3⟩,
          fun b hb => by
            by_cases hbb : b = bj
            · subst hbb
              rw [List.getD_eq_getElem _ d.nX (by simp [seen', hslen]; exact hb), List.getElem_set_self]
              exact Or.inl le_rfl
            · rw [List.getD_eq_getElem _ d.nX (by simp [seen', hslen]; exact hb),
                  List.getElem_set_ne (Ne.symm hbb), ← List.getD_eq_getElem _ d.nX (by wr_omega)]
              exact hs_le b hb⟩
      sep_step -- j := j + 1
  · have hjeq : j = d.j1 := by wr_omega
    subst hjeq
    sep_step -- return out

/-- Outer-sweep invariant for Pass 4b (`refDedupEmitAll`). -/
def DedupEmitAllInv (nX : ℕ) (head buf seen : List ℕ) (a : ℕ) (allEm : List (ℕ × ℕ)) : Prop :=
  allEm.length ≤ head.getD a 0 ∧
  allEm.Nodup ∧
  (∀ p ∈ allEm, p.1 < a ∧ p.1 < p.2 ∧ p.2 < nX) ∧
  (∀ x < a, ∀ y, (x, y) ∈ allEm ↔ ∃ r, head.getD x 0 ≤ r ∧ r < head.getD (x + 1) 0 ∧ buf.getD r 0 = y) ∧
  seen.length = nX ∧
  (∀ b < nX, seen.getD b nX < a ∨ seen.getD b nX = nX)

structure RefDedupEmitAllIn where
  nX : ℕ
  head : List ℕ
  buf : List ℕ

def refDedupEmitAllSpec (ws : ℕ) : Spec RefDedupEmitAllIn where
  pre := fun d args =>
    ⨆ (pHead : ℕ) (pBuf : ℕ) (pSeen : ℕ) (pPairs : ℕ),
      ⌜args = [d.nX, pHead, pBuf, pSeen, pPairs] ∧
        d.head.length = d.nX + 1 ∧
        d.head.getD 0 0 = 0 ∧
        d.head.getD d.nX 0 = d.buf.length ∧
        (∀ a < d.nX, d.head.getD a 0 ≤ d.head.getD (a + 1) 0) ∧
        (∀ a < d.nX, ∀ r, d.head.getD a 0 ≤ r → r < d.head.getD (a + 1) 0 →
          a < d.buf.getD r 0 ∧ d.buf.getD r 0 < d.nX) ∧
        d.nX + 3 * d.buf.length + 32 < 2 ^ ws ∧
        pPairs + 2 * d.buf.length ≤ 2 ^ ws⌝ *
      Assn.list pHead d.head *
      Assn.list pBuf d.buf *
      Assn.list pSeen (List.replicate d.nX d.nX) *
      Assn.block pPairs (2 * d.buf.length)
  post := fun d args mOut =>
    ⨆ (pHead : ℕ) (pBuf : ℕ) (pSeen : ℕ) (pPairs : ℕ) (seenF : List ℕ) (allEm : List (ℕ × ℕ)),
      ⌜args = [d.nX, pHead, pBuf, pSeen, pPairs] ∧
        mOut = allEm.length ∧
        allEm.length ≤ d.buf.length ∧
        allEm.Nodup ∧
        (∀ p ∈ allEm, p.1 < p.2 ∧ p.2 < d.nX) ∧
        (∀ x < d.nX, ∀ y, (x, y) ∈ allEm ↔
          ∃ r, d.head.getD x 0 ≤ r ∧ r < d.head.getD (x + 1) 0 ∧ d.buf.getD r 0 = y) ∧
        seenF.length = d.nX⌝ *
      Assn.list pHead d.head *
      Assn.list pBuf d.buf *
      Assn.list pSeen seenF *
      Assn.list pPairs (dedupFlatPairs allEm) *
      Assn.block (pPairs + 2 * allEm.length) (2 * (d.buf.length - allEm.length))

theorem refDedupEmitAll_meets {ws : ℕ} {prog : Program} {f emitRowP : ℕ} {Krow : ℕ}
    (hf : prog.procs[f]? = some (refDedupEmitAll emitRowP))
    (hrow : Meets ws prog emitRowP ((refDedupEmitRowSpec ws).withCost fun d _ => Krow * (d.j1 - d.j0) + 25)) :
    Meets ws prog f ((refDedupEmitAllSpec ws).withCost fun d _ =>
      Krow * d.buf.length + 70 * d.nX + 35) := by
  sep_enter d with hhlen hh0 hhn hmono hbuf_rng hws hpP_end
  sep_words
  have hhead_le_buf : ∀ a ≤ d.nX, d.head.getD a 0 ≤ d.buf.length := by
    intro a ha
    have hdesc : ∀ k, a + k ≤ d.nX → d.head.getD a 0 ≤ d.head.getD (a + k) 0 := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        exact le_trans (ih (by wr_omega)) (hmono (a + k) (by wr_omega))
    have := hdesc (d.nX - a) (by wr_omega)
    rw [show a + (d.nX - a) = d.nX by wr_omega, hhn] at this
    exact this
  have hinv0 : DedupEmitAllInv d.nX d.head d.buf (List.replicate d.nX d.nX) 0 [] := by
    refine ⟨by simp, List.nodup_nil, by simp, by intro x hx; wr_omega, by simp, fun b hb => ?_⟩
    rw [List.getD_eq_getElem _ d.nX (by simp; exact hb), List.getElem_replicate]
    exact Or.inr rfl
  sep_apply (show Assn.block pPairs (2 * d.buf.length) =
    Assn.list pPairs (dedupFlatPairs []) *
    Assn.block (pPairs + 2 * ([] : List (ℕ × ℕ)).length) (2 * (d.buf.length - ([] : List (ℕ × ℕ)).length)) from by simp [dedupFlatPairs])
  sep_step -- mOut := 0
  sep_step -- a := 0
  sep_while (fun st : ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ =>
    let a := st.1
    let seen := st.2.1
    let allEm := st.2.2.1
    (⟨[d.nX, pHead, pBuf, pSeen, pPairs, allEm.length, a, st.2.2.2.1, st.2.2.2.2],
      a ≤ d.nX ∧ DedupEmitAllInv d.nX d.head d.buf seen a allEm,
      Krow * (d.buf.length - d.head.getD a 0) + 70 * (d.nX - a) + 12,
      [Assn.list pHead d.head,
       Assn.list pBuf d.buf,
       Assn.list pSeen seen,
       Assn.list pPairs (dedupFlatPairs allEm),
       Assn.block (pPairs + 2 * allEm.length) (2 * (d.buf.length - allEm.length))]⟩ : SInv))
    (fun st => d.nX - st.1)
    from (0, List.replicate d.nX d.nX, [], 0, 0) with ⟨a, seen, allEm, j0_old, j1_old⟩
  · rcases hinv_1 with ⟨hall_len, hall_nd, hall_prop, hall_iff, hslen, hs_lt⟩
    have ha_lt : a < d.nX := by wr_omega
    have hj0_le_j1 : d.head.getD a 0 ≤ d.head.getD (a + 1) 0 := hmono a ha_lt
    have hj1_le_buf : d.head.getD (a + 1) 0 ≤ d.buf.length := hhead_le_buf (a + 1) (by wr_omega)
    have hj0_eq : d.head[a]'(by wr_omega) = d.head.getD a 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hj1_eq : d.head[a + 1]'(by wr_omega) = d.head.getD (a + 1) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hbuf_a := hbuf_rng a ha_lt
    sep_step -- j0 := mem[pHead + a]
    subst j0
    sep_step -- j1 := mem[pHead + a + 1]
    subst j1
    sep_step from (⟨d.nX, a, d.head.getD a 0, d.head.getD (a + 1) 0, allEm.length, d.buf.length, d.buf, seen⟩ : RefDedupEmitRowIn)
    rcases ‹DedupEmitRowInv d.nX a (d.head.getD a 0) d.buf seenF (d.head.getD (a + 1) 0) em› with
      ⟨hem_len, hem_nd, hem_prop, hem_iff, hsF_len, hsF_iff, hsF_le⟩
    wr_set allEm' := allEm ++ em
    have hmerge : Assn.list pPairs (dedupFlatPairs allEm) *
        Assn.list (pPairs + 2 * allEm.length) (dedupFlatPairs em) =
        Assn.list pPairs (dedupFlatPairs allEm') := by
      simp only [allEm', dedupFlatPairs_append, Assn.list_append, dedupFlatPairs_length]
    sep_apply hmerge
    have hlen_eq : allEm.length + em.length = allEm'.length := (List.length_append).symm
    rw [hlen_eq]
    have hinv' : DedupEmitAllInv d.nX d.head d.buf seenF (a + 1) allEm' := by
      refine ⟨by rw [← hlen_eq]; wr_omega,
        List.nodup_append.mpr ⟨hall_nd, hem_nd, fun x hx y hy heq => by
          subst heq
          have h1 := (hall_prop x hx).1
          have h2 := (hem_prop x hy).1
          wr_omega⟩,
        fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · have := hall_prop p hp1; exact ⟨by wr_omega, this.2.1, this.2.2⟩
          · have := hem_prop p hp2; exact ⟨by wr_omega, by rw [this.1]; exact this.2.1, this.2.2⟩,
        fun x hx y => by
          simp only [allEm', List.mem_append]
          by_cases hxa : x = a
          · subst hxa
            constructor
            · rintro (h1 | h2)
              · exfalso; have := (hall_prop _ h1).1; wr_omega
              · exact (hem_iff y).mp h2
            · intro h; exact Or.inr ((hem_iff y).mpr h)
          · constructor
            · rintro (h1 | h2)
              · exact (hall_iff x (by wr_omega) y).mp h1
              · exfalso; have := (hem_prop _ h2).1; wr_omega
            · intro h; exact Or.inl ((hall_iff x (by wr_omega) y).mpr h),
        hsF_len,
        fun b hb => by
          rcases hsF_le b hb with hle | heq
          · exact Or.inl (by wr_omega)
          · exact Or.inr heq⟩
    have hbuf_split : d.buf.length - d.head.getD a 0 =
        (d.head.getD (a + 1) 0 - d.head.getD a 0) + (d.buf.length - d.head.getD (a + 1) 0) := by wr_omega
    have hcr : (Krow : ℤ) * (d.buf.length - d.head.getD (a + 1) 0 : ℕ) + 70 * (d.nX - (a + 1) : ℕ) + 12 ≤
        (Krow : ℤ) * (d.buf.length - d.head.getD a 0 : ℕ) + 70 * (d.nX - a : ℕ) + 12 - 20 -
          (Krow * (d.head.getD (a + 1) 0 - d.head.getD a 0) + 25 : ℕ) - 18 := by
      have hm1 : (Krow : ℤ) * (d.buf.length - d.head.getD a 0 : ℕ) =
          (Krow : ℤ) * (d.head.getD (a + 1) 0 - d.head.getD a 0 : ℕ) +
          (Krow : ℤ) * (d.buf.length - d.head.getD (a + 1) 0 : ℕ) := by
        rw [hbuf_split]; push_cast; ring
      have hna : ((d.nX - a : ℕ) : ℤ) = ((d.nX - (a + 1) : ℕ) : ℤ) + 1 := by wr_omega
      push_cast; wr_linarith
    sep_step -- a := a + 1
  · rcases hinv_1 with ⟨hall_len, hall_nd, hall_prop, hall_iff, hslen, _⟩
    have ha_eq : a = d.nX := by wr_omega
    subst ha_eq
    rw [hhn] at hall_len ⊢
    have hall_lt : ∀ p ∈ allEm, p.1 < p.2 ∧ p.2 < d.nX := fun p hp => (hall_prop p hp).2
    sep_step -- return mOut

/-- Specification for top-level `refDedupGraph` (`O(nX + mRaw + 1)`). -/
structure RefDedupGraphIn where
  nX : ℕ
  rawA : List ℕ
  rawB : List ℕ

def refDedupGraphSpec (ws : ℕ) : Spec RefDedupGraphIn where
  pre := fun d args =>
    ⨆ (pRawA : ℕ) (pRawB : ℕ) (pCnt : ℕ) (pHead : ℕ) (pBuf : ℕ) (pSeen : ℕ) (pGOut : ℕ),
      ⌜args = [d.nX, pRawA, pRawB, d.rawA.length, pCnt, pHead, pBuf, pSeen, pGOut] ∧
        d.rawB.length = d.rawA.length ∧
        (∀ i < d.rawA.length, d.rawA.getD i 0 < d.rawB.getD i 0 ∧ d.rawB.getD i 0 < d.nX) ∧
        d.nX + 3 * d.rawA.length + 32 < 2 ^ ws ∧
        pGOut + 2 + 2 * d.rawA.length < 2 ^ ws⌝ *
      Assn.list pRawA d.rawA *
      Assn.list pRawB d.rawB *
      Assn.block pCnt d.nX *
      Assn.block pHead (d.nX + 1) *
      Assn.block pBuf d.rawA.length *
      Assn.block pSeen d.nX *
      Assn.block pGOut (2 + 2 * d.rawA.length)
  post := fun d args mOut =>
    ⨆ (pRawA : ℕ) (pRawB : ℕ) (pCnt : ℕ) (pHead : ℕ) (pBuf : ℕ) (pSeen : ℕ) (pGOut : ℕ)
      (G : Graph),
      ⌜args = [d.nX, pRawA, pRawB, d.rawA.length, pCnt, pHead, pBuf, pSeen, pGOut] ∧
        G.n = d.nX ∧ mOut = G.m ∧ G.m ≤ d.rawA.length ∧ G.IsSimple ∧
        (∀ a b, G.adj.Adj a b ↔
          ∃ i < d.rawA.length,
            (d.rawA.getD i 0 = a ∧ d.rawB.getD i 0 = b) ∨
            (d.rawA.getD i 0 = b ∧ d.rawB.getD i 0 = a))⌝ *
      Assn.list pRawA d.rawA *
      Assn.list pRawB d.rawB *
      Assn.block pCnt d.nX *
      Assn.block pHead (d.nX + 1) *
      Assn.block pBuf d.rawA.length *
      Assn.block pSeen d.nX *
      Assn.list pGOut (Graph.encode G) *
      Assn.block (pGOut + 2 + 2 * G.m) (2 * (d.rawA.length - G.m))

theorem refDedupGraph_meets {ws : ℕ} {prog : Program} {f fillP countP prefP scatP emitAllP : ℕ}
    {Kfill Cfill Kcnt Kpref Kscat KeM KeN : ℕ}
    (hf : prog.procs[f]? = some (refDedupGraph fillP countP prefP scatP emitAllP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * x.1.length + Cfill))
    (hcnt : Meets ws prog countP ((refDedupCountSpec ws).withCost fun d _ => Kcnt * d.rawA.length + 25))
    (hpref : Meets ws prog prefP ((refDedupPrefixSpec ws).withCost fun cnt _ => Kpref * cnt.length + 35))
    (hscat : Meets ws prog scatP ((refDedupScatterSpec ws).withCost fun d _ => Kscat * d.rawA.length + 25))
    (hemit : Meets ws prog emitAllP ((refDedupEmitAllSpec ws).withCost fun d _ => KeM * d.buf.length + KeN * d.nX + 35)) :
    Meets ws prog f ((refDedupGraphSpec ws).withCost fun d _ =>
      (2 * Kfill + Kpref + KeN) * d.nX + (Kcnt + Kscat + KeM) * d.rawA.length + 2 * Cfill + 220) := by
  sep_enter d with hrawB hraw hws hpG_lt
  sep_apply (show Assn.block pCnt d.nX =
    ⨆ initC : List ℕ, ⌜initC.length = d.nX⌝ * Assn.list pCnt initC from rfl)
  sep_apply (show Assn.block pBuf d.rawA.length =
    ⨆ initB : List ℕ, ⌜initB.length = d.rawA.length⌝ * Assn.list pBuf initB from rfl)
  sep_apply (show Assn.block pSeen d.nX =
    ⨆ initS : List ℕ, ⌜initS.length = d.nX⌝ * Assn.list pSeen initS from rfl)
  sep_apply (show Assn.block pGOut (2 + 2 * d.rawA.length) =
    ⨆ initG : List ℕ, ⌜initG.length = 2 + 2 * d.rawA.length⌝ * Assn.list pGOut initG from rfl)
  sep_words
  have hpG_end : pGOut + (2 + 2 * d.rawA.length) ≤ 2 ^ ws := by wr_omega
  have hpG2_ws : pGOut + 2 < 2 ^ ws := by wr_omega
  sep_apply (Assn.list_le_block (a := pGOut) ‹initG.length = 2 + 2 * d.rawA.length›)
  sep_apply (block_pop_two_dd pGOut (2 + 2 * d.rawA.length) (by wr_omega))
  have hrawA_lt : ∀ i < d.rawA.length, d.rawA.getD i 0 < d.nX := fun i hi => by
    have := hraw i hi; wr_omega
  wr_set cnt := dedupCountModel d.rawA (List.replicate d.nX 0) d.rawA.length
  have hcnt_len : cnt.length = d.nX := by rw [dedupCountModel_length, List.length_replicate]
  have hcnt_sum : cnt.sum = d.rawA.length := dedupCountModel_sum d.nX d.rawA d.rawA.length hrawA_lt
  sep_step from (initC, 0) -- fillP(pCnt, nX, 0)
  rw [‹initC.length = d.nX›]
  sep_step from (⟨d.nX, d.rawA⟩ : RefDedupCountIn) -- countP
  sep_step from cnt -- prefP
  sep_step from (⟨d.nX, d.rawA, d.rawB, cnt, initB⟩ : RefDedupScatterIn) -- scatP
  sep_step from (initS, d.nX) -- fillP(pSeen, nX, nX)
  rw [‹initS.length = d.nX›]
  sep_step -- mem[pGOut] := nX
  have hhlen : (dedupHeadList cnt).length = d.nX + 1 := by rw [dedupHeadList_length, hcnt_len]
  have hh0 : (dedupHeadList cnt).getD 0 0 = 0 := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), dedupHeadList_getElem cnt (by wr_omega)]; simp
  have hhn : (dedupHeadList cnt).getD d.nX 0 = bufF.length := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), dedupHeadList_getElem cnt (by wr_omega),
        show cnt.take d.nX = cnt from hcnt_len ▸ List.take_length, hcnt_sum, ‹bufF.length = d.rawA.length›]
  have hmono : ∀ a < d.nX, (dedupHeadList cnt).getD a 0 ≤ (dedupHeadList cnt).getD (a + 1) 0 := fun a ha => by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), dedupHeadList_getElem cnt (by wr_omega),
        List.getD_eq_getElem _ 0 (by wr_omega), dedupHeadList_getElem cnt (by wr_omega)]
    exact take_sum_mono cnt (by wr_omega)
  have hscat_mem : ∀ a < d.nX, ∀ b,
      (∃ j, (dedupHeadList cnt).getD a 0 ≤ j ∧ j < (dedupHeadList cnt).getD (a + 1) 0 ∧ bufF.getD j 0 = b) ↔
      (∃ i < d.rawA.length, d.rawA.getD i 0 = a ∧ d.rawB.getD i 0 = b) := by assumption
  have hbuf_rng : ∀ a < d.nX, ∀ r, (dedupHeadList cnt).getD a 0 ≤ r → r < (dedupHeadList cnt).getD (a + 1) 0 →
      a < bufF.getD r 0 ∧ bufF.getD r 0 < d.nX := fun a ha r hr1 hr2 => by
    obtain ⟨i, hi, h1, h2⟩ := (hscat_mem a ha (bufF.getD r 0)).mp ⟨r, hr1, hr2, rfl⟩
    rw [← h1, ← h2]; exact hraw i hi
  have hrem_eq : 2 + 2 * d.rawA.length - 2 = 2 * bufF.length := by wr_omega
  rw [hrem_eq]
  sep_step from (⟨d.nX, dedupHeadList cnt, bufF⟩ : RefDedupEmitAllIn) -- emitAllP
  sep_step -- mem[pGOut + 1] := mOut
  have hall_lt : ∀ p ∈ allEm, p.1 < p.2 ∧ p.2 < d.nX := by assumption
  have hemit_mem : ∀ x < d.nX, ∀ y, (x, y) ∈ allEm ↔
      ∃ r, (dedupHeadList cnt).getD x 0 ≤ r ∧ r < (dedupHeadList cnt).getD (x + 1) 0 ∧ bufF.getD r 0 = y := by assumption
  wr_set G : Graph := ⟨d.nX, allEm⟩
  have hG_simp : G.IsSimple := by
    refine ⟨fun e he => ⟨by have := hall_lt e he; dsimp [G]; wr_omega, by have := hall_lt e he; dsimp [G]; exact this.2⟩,
      fun e he => by have := hall_lt e he; wr_omega, ?_⟩
    rw [List.nodup_map_iff_inj_on ‹allEm.Nodup›]
    intro p hp q hq heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have := hall_lt p hp; have := hall_lt q hq; wr_omega
  have hG_adj : ∀ a b, G.adj.Adj a b ↔
      ∃ i < d.rawA.length,
        (d.rawA.getD i 0 = a ∧ d.rawB.getD i 0 = b) ∨
        (d.rawA.getD i 0 = b ∧ d.rawB.getD i 0 = a) := by
    intro a b
    constructor
    · rintro ⟨hne, e, he, hj⟩
      have he_lt := hall_lt e he
      have he_a : e.1 < d.nX := by wr_omega
      obtain ⟨r, hr1, hr2, hbr⟩ := (hemit_mem e.1 he_a e.2).mp he
      obtain ⟨i, hi, h1, h2⟩ := (hscat_mem e.1 he_a e.2).mp ⟨r, hr1, hr2, hbr⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, hi, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨i, hi, Or.inr ⟨h1, h2⟩⟩
    · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hri := hraw i hi
        have ha_lt : a < d.nX := by wr_omega
        obtain ⟨r, hr1, hr2, hbr⟩ := (hscat_mem a ha_lt b).mpr ⟨i, hi, h1, h2⟩
        have hmem := (hemit_mem a ha_lt b).mpr ⟨r, hr1, hr2, hbr⟩
        exact ⟨by wr_omega, (a, b), hmem, Or.inl ⟨rfl, rfl⟩⟩
      · have hri := hraw i hi
        have hb_lt : b < d.nX := by wr_omega
        obtain ⟨r, hr1, hr2, hbr⟩ := (hscat_mem b hb_lt a).mpr ⟨i, hi, h1, h2⟩
        have hmem := (hemit_mem b hb_lt a).mpr ⟨r, hr1, hr2, hbr⟩
        exact ⟨by wr_omega, (b, a), hmem, Or.inr ⟨rfl, rfl⟩⟩
  have hG_enc : Assn.list pGOut [d.nX, allEm.length] *
      Assn.list (pGOut + 2) (dedupFlatPairs allEm) = Assn.list pGOut (Graph.encode G) := by
    have h1 := Assn.list_append pGOut [d.nX, allEm.length] (dedupFlatPairs allEm)
    simpa [Graph.encode, encPairs, dedupFlatPairs, G] using h1.symm
  sep_apply hG_enc
  sep_apply (Assn.list_le_block (a := pCnt) ‹curCntF.length = d.nX›)
  sep_apply (Assn.list_le_block (a := pHead) hhlen)
  sep_apply (Assn.list_le_block (a := pBuf) ‹bufF.length = d.rawA.length›)
  sep_apply (Assn.list_le_block (a := pSeen) ‹seenF.length = d.nX›)
  have hGm_le : G.m ≤ d.rawA.length := by dsimp [G, Graph.m]; wr_omega
  have htail_eq : 2 * (bufF.length - allEm.length) = 2 * (d.rawA.length - G.m) := by
    dsimp [G, Graph.m]; wr_omega
  rw [htail_eq]
  sep_step -- return mOut
  rw [hcnt_len, ‹bufF.length = d.rawA.length›]; push_cast; wr_linarith

/-! ## Module Assembly: `refineDedupMod` -/

/-- Deterministic Word-RAM module for 1-pass bucket edge deduplication (`refDedupGraph`). -/
def refineDedupMod : WordRAM.Module String :=
  ⟨[("refDedupCount", fun _ => refDedupCount),
    ("refDedupPrefix", fun _ => refDedupPrefix),
    ("refDedupScatter", fun _ => refDedupScatter),
    ("refDedupEmitRow", fun _ => refDedupEmitRow),
    ("refDedupEmitAll", fun idx => refDedupEmitAll (idx "refDedupEmitRow")),
    ("refDedupGraph", fun idx => refDedupGraph (idx "fill") (idx "refDedupCount")
      (idx "refDedupPrefix") (idx "refDedupScatter") (idx "refDedupEmitAll"))]⟩

theorem refineDedupMod_noRand : refineDedupMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [refineDedupMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h <;> cases h <;>
    simp [refDedupCount, refDedupPrefix, refDedupScatter, refDedupEmitRow, refDedupEmitAll,
      refDedupGraph, Stmt.NoRand]

theorem refineDedupMod_meetsO (Kfill : ℕ) :
    ∃ Kded : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      refineDedupMod.Placed prog idx →
      Meets ws prog (idx "fill") ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1)) →
      Meets ws prog (idx "refDedupGraph")
        ((refDedupGraphSpec ws).withCost fun d _ => Kded * (d.nX + d.rawA.length + 1)) := by
  refine ⟨2 * Kfill + 220, fun {ws prog idx} hpl hKfill => ?_⟩
  have hfill' : Meets ws prog (idx "fill") ((fillSpec ws).withCost fun x _ => Kfill * x.1.length + Kfill) :=
    hKfill.withCost_mono fun x _ => by wr_nlinarith
  have hcnt := refDedupCount_meets (ws := ws) (hpl "refDedupCount" (fun _ => refDedupCount) (by first | mem_step | simp [refineDedupMod]))
  have hpref := refDedupPrefix_meets (ws := ws) (hpl "refDedupPrefix" (fun _ => refDedupPrefix) (by first | mem_step | simp [refineDedupMod]))
  have hscat := refDedupScatter_meets (ws := ws) (hpl "refDedupScatter" (fun _ => refDedupScatter) (by first | mem_step | simp [refineDedupMod]))
  have hrow := refDedupEmitRow_meets (ws := ws) (hpl "refDedupEmitRow" (fun _ => refDedupEmitRow) (by first | mem_step | simp [refineDedupMod]))
  have hall := refDedupEmitAll_meets (hpl "refDedupEmitAll" (fun idx => refDedupEmitAll (idx "refDedupEmitRow"))
    (by first | mem_step | simp [refineDedupMod])) hrow
  have hgr := refDedupGraph_meets (hpl "refDedupGraph"
    (fun idx => refDedupGraph (idx "fill") (idx "refDedupCount") (idx "refDedupPrefix")
      (idx "refDedupScatter") (idx "refDedupEmitAll")) (by first | mem_step | simp [refineDedupMod]))
    hfill' hcnt hpref hscat hall
  exact hgr.withCost_mono fun d _ => by wr_nlinarith

end RefDedupMath

end MinorDecomp.Dyn
