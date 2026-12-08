module

public import WordRAM.Std.Adjacency
public import WordRAM.Std.SortRec
import MinorDecomp.Wram.FastArithHook

/-!
# Stable linear-time counting sort on fixed-width records

This file implements and verifies stable counting sort on lists of uniform-width records in the
second layer of `wordram`:

* `countSortList B kf L`: pure specification — stably sorts `L` by field `kf` over keys
  `0, …, B - 1`, preserving relative order of equal keys (`countSortList_stable`) and permuting `L`
  (`countSortList_perm`).
* `csCount`: counts occurrences of each key `< B` in `O(n + 1)` time.
* `csFill`: scatters records backwards into `dst` using prefix sums and `WordRAM.Std.copySlice`
  in `O((m + 1) * n + 1)` time.
* `countSortRec`: combines `fill`, `csCount`, `prefixSums`, and `csFill` to stably sort `n`
  records of width `m` with keys `< B` in `O((m + 1) * n + B + 1)` time.

Used by the Lemma 11.2 (Bag ownership) algorithm for linear-time radix sorting by `(bag, u, v)`
and `(u, v)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure specification of stable counting sort -/

/-- Records of `L` whose `kf`-th field equals `k`, in their original order. -/
def csBucket (kf k : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.filter fun r => decide (r.getD kf 0 = k)

/-- Stable counting sort of `L` by field `kf` over keys `0, …, B - 1`. -/
def countSortList (B kf : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  (List.range B).flatMap fun k => csBucket kf k L

/-- Number of records among the first `i` of `L` whose `kf`-th field equals `k`. -/
def csCntKey (kf : ℕ) (L : List (List ℕ)) (i k : ℕ) : ℕ :=
  ((L.take i).filter fun r => decide (r.getD kf 0 = k)).length

/-- Starting index of bucket `k` in `countSortList B kf L`. -/
def csBucketStart (kf : ℕ) (L : List (List ℕ)) (k : ℕ) : ℕ :=
  ((List.range k).map fun j => (csBucket kf j L).length).sum

lemma csBucketStart_succ (kf : ℕ) (L : List (List ℕ)) (k : ℕ) :
    csBucketStart kf L (k + 1) = csBucketStart kf L k + (csBucket kf k L).length := by
  simp [csBucketStart, List.range_succ]

lemma csBucketStart_mono (kf : ℕ) (L : List (List ℕ)) {a b : ℕ} (h : a ≤ b) :
    csBucketStart kf L a ≤ csBucketStart kf L b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [csBucketStart_succ]; wr_omega

lemma length_csBucket (kf : ℕ) (L : List (List ℕ)) (k : ℕ) :
    (csBucket kf k L).length = csCntKey kf L L.length k := by
  simp [csBucket, csCntKey]

lemma csCntKey_zero (kf : ℕ) (L : List (List ℕ)) (k : ℕ) : csCntKey kf L 0 k = 0 := by
  simp [csCntKey]

lemma csCntKey_succ {kf : ℕ} {L : List (List ℕ)} {i : ℕ} (hi : i < L.length) (k : ℕ) :
    csCntKey kf L (i + 1) k = csCntKey kf L i k + if L[i].getD kf 0 = k then 1 else 0 := by
  simp only [csCntKey, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filter_append, List.length_append]
  by_cases h : L[i].getD kf 0 = k
  · rw [ite_pos' h, List.filter_cons, decide_eq_true h]; rfl
  · rw [ite_neg' h, List.filter_cons, decide_eq_false h]; rfl

lemma csCntKey_le (kf : ℕ) (L : List (List ℕ)) (i k : ℕ) : csCntKey kf L i k ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

lemma countSortList_succ (B kf : ℕ) (L : List (List ℕ)) :
    countSortList (B + 1) kf L = countSortList B kf L ++ csBucket kf B L := by
  simp [countSortList, List.range_succ, List.flatMap_append]

lemma length_countSortList_eq_start (B kf : ℕ) (L : List (List ℕ)) :
    (countSortList B kf L).length = csBucketStart kf L B := by
  induction B with
  | zero => rfl
  | succ B ih => rw [countSortList_succ, List.length_append, ih, csBucketStart_succ]

/-- `countSortList B kf L` is a permutation of `L` whenever all keys are `< B`. -/
theorem countSortList_perm {B kf : ℕ} {L : List (List ℕ)}
    (hB : ∀ r ∈ L, r.getD kf 0 < B) : (countSortList B kf L).Perm L := by
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x.getD kf 0 < B
  · have hcount : ∀ n, (countSortList n kf L).count x =
        if x.getD kf 0 < n then L.count x else 0 := by
      intro n
      induction n with
      | zero => simp [countSortList]
      | succ n ih =>
        rw [countSortList_succ, List.count_append, ih]
        by_cases hlt : x.getD kf 0 < n
        · have hne : x.getD kf 0 ≠ n := by wr_omega
          have h0 : (csBucket kf n L).count x = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            simp only [csBucket, List.mem_filter, decide_eq_true_eq] at hmem
            exact hne hmem.2
          rw [ite_pos' hlt, ite_pos' (Nat.lt_succ_of_lt hlt), h0, Nat.add_zero]
        · by_cases heq : x.getD kf 0 = n
          · have hcb : (csBucket kf n L).count x = L.count x := by
              unfold csBucket
              rw [List.count_filter]
              simp [List.getD_eq_getElem?_getD] at heq ⊢
              exact heq
            rw [ite_neg' hlt, ite_pos' (by wr_omega : x.getD kf 0 < n + 1), Nat.zero_add, hcb]
          · have h0 : (csBucket kf n L).count x = 0 := by
              rw [List.count_eq_zero]
              intro hmem
              simp only [csBucket, List.mem_filter, decide_eq_true_eq] at hmem
              exact heq hmem.2
            rw [ite_neg' hlt, ite_neg' (by wr_omega : ¬ x.getD kf 0 < n + 1), h0]
    rw [hcount B, ite_pos' hx]
  · have hL0 : L.count x = 0 := List.count_eq_zero.mpr fun hm => hx (hB x hm)
    have hC0 : (countSortList B kf L).count x = 0 := by
      rw [List.count_eq_zero]
      intro hm
      simp only [countSortList, List.mem_flatMap, List.mem_range, csBucket, List.mem_filter,
        decide_eq_true_eq] at hm
      rcases hm with ⟨k, hk, _, hxk⟩
      exact hx (hxk ▸ hk)
    rw [hL0, hC0]

lemma csBucketStart_eq_length {B kf : ℕ} {L : List (List ℕ)}
    (hB : ∀ r ∈ L, r.getD kf 0 < B) : csBucketStart kf L B = L.length := by
  rw [← length_countSortList_eq_start, (countSortList_perm hB).length_eq]

lemma countSortList_length {B kf : ℕ} {L : List (List ℕ)}
    (hB : ∀ r ∈ L, r.getD kf 0 < B) : (countSortList B kf L).length = L.length :=
  (countSortList_perm hB).length_eq

lemma countSortList_uniform {B kf m : ℕ} {L : List (List ℕ)}
    (hU : Uniform m L) (hB : ∀ r ∈ L, r.getD kf 0 < B) :
    Uniform m (countSortList B kf L) :=
  hU.perm (countSortList_perm hB)

/-- **Stability of `countSortList`**: if `L` is `Pairwise R`, then `countSortList B kf L` is
`Pairwise` for the lexicographic order `(field kf, R)`. -/
theorem countSortList_stable {B kf : ℕ} {L : List (List ℕ)} {R : List ℕ → List ℕ → Prop}
    (hP : L.Pairwise R) :
    (countSortList B kf L).Pairwise fun a b =>
      a.getD kf 0 < b.getD kf 0 ∨ (a.getD kf 0 = b.getD kf 0 ∧ R a b) := by
  unfold countSortList
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro k _
    have hfilt : (csBucket kf k L).Pairwise fun a b =>
        a.getD kf 0 = k ∧ b.getD kf 0 = k ∧ R a b := by
      have hp' := hP.filter (fun r => decide (r.getD kf 0 = k))
      rw [List.pairwise_iff_getElem] at hp' ⊢
      intro i j hi hj hij
      have hmi := List.getElem_mem hi
      have hmj := List.getElem_mem hj
      simp only [csBucket, List.mem_filter, decide_eq_true_eq] at hmi hmj
      exact ⟨hmi.2, hmj.2, hp' i j hi hj hij⟩
    exact hfilt.imp fun ⟨ha, hb, hr⟩ => Or.inr ⟨ha.trans hb.symm, hr⟩
  · refine (List.pairwise_lt_range).imp_of_mem ?_
    intro k₁ k₂ _ _ hlt a ha b hb
    simp only [csBucket, List.mem_filter, decide_eq_true_eq] at ha hb
    exact Or.inl (by wr_omega)

/-- Record `i` of `L`, with key `k = L[i].getD kf 0`, sits at index `csCntKey kf L i k` of
`csBucket kf k L`. -/
lemma csBucket_getElem_cntKey {kf : ℕ} {L : List (List ℕ)} {i : ℕ} (hi : i < L.length) :
    let k := L[i].getD kf 0
    ∃ h : csCntKey kf L i k < (csBucket kf k L).length,
      (csBucket kf k L)[csCntKey kf L i k]'h = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons r L ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, csCntKey, List.take_zero, List.filter_nil, List.length_nil]
      refine ⟨?_, ?_⟩ <;> simp [csBucket]
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      obtain ⟨h, heq⟩ := ih hi'
      simp only [List.getElem_cons_succ] at h heq ⊢
      by_cases hr : r.getD kf 0 = L[i].getD kf 0
      · have hcnt : csCntKey kf (r :: L) (i + 1) (L[i].getD kf 0) =
            csCntKey kf L i (L[i].getD kf 0) + 1 := by
          unfold csCntKey
          rw [List.take_succ_cons, List.filter_cons, ite_pos' (decide_eq_true hr), List.length_cons]
        have hbk : csBucket kf (L[i].getD kf 0) (r :: L) =
            r :: csBucket kf (L[i].getD kf 0) L := by
          unfold csBucket
          rw [List.filter_cons, ite_pos' (decide_eq_true hr)]
        refine ⟨by rw [hcnt, hbk, List.length_cons]; wr_omega, ?_⟩
        simp only [hcnt, hbk, List.getElem_cons_succ]
        exact heq
      · have hcnt : csCntKey kf (r :: L) (i + 1) (L[i].getD kf 0) =
            csCntKey kf L i (L[i].getD kf 0) := by
          unfold csCntKey
          rw [List.take_succ_cons, List.filter_cons, decide_eq_false hr]
          rfl
        have hbk : csBucket kf (L[i].getD kf 0) (r :: L) =
            csBucket kf (L[i].getD kf 0) L := by
          unfold csBucket
          rw [List.filter_cons, decide_eq_false hr]
          rfl
        refine ⟨by rw [hcnt, hbk]; exact h, ?_⟩
        simp only [hcnt, hbk]
        exact heq

/-- Index `csBucketStart kf L k + r` of `countSortList B kf L` is `(csBucket kf k L)[r]`. -/
lemma countSortList_getElem {B kf : ℕ} {L : List (List ℕ)} {k r : ℕ}
    (hk : k < B) (hr : r < (csBucket kf k L).length)
    (hlt : csBucketStart kf L k + r < (countSortList B kf L).length) :
    (countSortList B kf L)[csBucketStart kf L k + r]'hlt = (csBucket kf k L)[r]'hr := by
  induction B with
  | zero => wr_omega
  | succ B ih =>
    simp only [countSortList_succ] at hlt ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have hlt' : csBucketStart kf L k + r < (countSortList B kf L).length := by
        rw [length_countSortList_eq_start]
        have hm := csBucketStart_mono kf L (show k + 1 ≤ B by wr_omega)
        rw [csBucketStart_succ] at hm; wr_omega
      rw [List.getElem_append_left hlt', ih hk' hlt']
    · have hge : (countSortList k kf L).length ≤ csBucketStart kf L k + r := by
        rw [length_countSortList_eq_start]; wr_omega
      rw [List.getElem_append_right hge]
      have hsub : csBucketStart kf L k + r - (countSortList k kf L).length = r := by
        rw [length_countSortList_eq_start]; wr_omega
      simp [hsub]

/-- Record `i` of `L` sits at index `csBucketStart kf L (L[i].getD kf 0) + csCntKey kf L i (L[i].getD kf 0)`
of `countSortList B kf L`. -/
lemma countSortList_getElem_of_index {B kf : ℕ} {L : List (List ℕ)} {i : ℕ}
    (hB : ∀ r ∈ L, r.getD kf 0 < B) (hi : i < L.length) :
    let k := L[i].getD kf 0
    let q := csBucketStart kf L k + csCntKey kf L i k
    ∃ hq : q < (countSortList B kf L).length, (countSortList B kf L)[q]'hq = L[i] := by
  have hk : L[i].getD kf 0 < B := hB L[i] (List.getElem_mem hi)
  obtain ⟨hr, heq⟩ := csBucket_getElem_cntKey (kf := kf) hi
  have hq : csBucketStart kf L (L[i].getD kf 0) + csCntKey kf L i (L[i].getD kf 0) <
      (countSortList B kf L).length := by
    rw [length_countSortList_eq_start]
    have hm := csBucketStart_mono kf L (show L[i].getD kf 0 + 1 ≤ B by wr_omega)
    rw [csBucketStart_succ] at hm; wr_omega
  exact ⟨hq, (countSortList_getElem hk hr hq).trans heq⟩

/-! ## Step 1: Counting keys (`csCount`) -/

/-- The count array after processing the first `i` records of `L`. -/
def csCountList (B kf : ℕ) (L : List (List ℕ)) (i : ℕ) : List ℕ :=
  (List.range B).map fun k => csCntKey kf L i k

@[simp] lemma length_csCountList (B kf : ℕ) (L : List (List ℕ)) (i : ℕ) :
    (csCountList B kf L i).length = B := by
  simp [csCountList]

lemma csCountList_zero (B kf : ℕ) (L : List (List ℕ)) :
    csCountList B kf L 0 = List.replicate B 0 := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp [csCountList, csCntKey_zero]

lemma csCountList_getElem {B kf : ℕ} {L : List (List ℕ)} {i k : ℕ}
    (hk : k < (csCountList B kf L i).length) :
    (csCountList B kf L i)[k]'hk = csCntKey kf L i k := by
  simp [csCountList]

lemma csCountList_succ {B kf : ℕ} {L : List (List ℕ)} {i : ℕ} (hi : i < L.length) :
    (csCountList B kf L i).set (L[i].getD kf 0) (csCntKey kf L i (L[i].getD kf 0) + 1) =
      csCountList B kf L (i + 1) := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.length_set, length_csCountList] at hk
  simp only [List.getElem_set, csCountList, List.getElem_map, List.getElem_range]
  rw [csCntKey_succ hi]
  by_cases h : L[i].getD kf 0 = k
  · rw [ite_pos' h, ite_pos' h, h]
  · rw [ite_neg' h, ite_neg' h, Nat.add_zero]

/-- Count occurrences of key field `kf` across `n` records of width `m` at `src`, into `cnt`. -/
wram_def csCount (src, n, m, kf, cnt) {
  off := 0
  for i in 0 .. n {
    k := mem[src + off + kf]
    mem[cnt + k] := mem[cnt + k] + 1
    off := off + m
  }
  return 0
}

/-- Specification of `csCount`: counts field `kf` of each record of `L` into the zeroed array
`cnt` of length `B`. -/
def csCountSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List (List ℕ)) where
  pre := fun (B, m, kf, L) args => ⨆ (src : ℕ) (cnt : ℕ),
    ⌜args = [src, L.length, m, kf, cnt] ∧ Uniform m L ∧ kf < m ∧
      (∀ r ∈ L, r.getD kf 0 < B) ∧ L.length * m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src L.flatten * Assn.list cnt (List.replicate B 0)
  post := fun (B, m, kf, L) args v => ⨆ (src : ℕ) (cnt : ℕ),
    ⌜args = [src, L.length, m, kf, cnt] ∧ v = 0⌝ *
      Assn.list src L.flatten * Assn.list cnt (csCountList B kf L L.length)

theorem csCount_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some csCount) :
    Meets w p f ((csCountSpec w).withCost fun x _ => 45 * x.2.2.2.length + 25) := by
  sep_enter ⟨B, m, kf, L⟩
  sep_apply (congrArg (Assn.list cnt) (csCountList_zero B kf L)).symm
  have hflat : L.flatten.length = L.length * m := h.length_flatten
  sep_run
  sep_for (fun i (kv : ℕ) => ⟨[src, L.length, m, kf, cnt, i * m, i, kv], i ≤ L.length,
    35 * (L.length - i) + 5,
    [Assn.list src L.flatten, Assn.list cnt (csCountList B kf L i)]⟩) with kv
  · have hkf_lt : i * m + kf < L.flatten.length := by
      rw [hflat]
      have : i * m + m ≤ L.length * m := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hhi
      wr_omega
    have hk_eq : L.flatten[i * m + kf]'hkf_lt = L[i].getD kf 0 :=
      (h.getD_key 0 hhi h_1 hkf_lt).symm
    have hk_lt : L.flatten[i * m + kf]'hkf_lt < B := by
      rw [hk_eq]; exact h_2 L[i] (List.getElem_mem hhi)
    have hcl := length_csCountList B kf L i
    have hcnt_le : csCntKey kf L i (L[i].getD kf 0) < L.length := by
      have := csCntKey_le kf L i (L[i].getD kf 0); wr_omega
    have hoff_next : (i + 1) * m ≤ L.length * m := Nat.mul_le_mul_right m hhi
    sep_words
    sep_run
    · rw [csCountList_getElem, hk, hk_eq]; wr_omega
    · have : i * m + m = (i + 1) * m := by ring
      wr_omega
    · rw [csCountList_getElem, hk, hk_eq]
      exact csCountList_succ hhi
  · sep_run

/-! ## Step 2: Prefix sums to bucket offsets, and backwards scatter (`csFill`) -/

/-- The offset array while records `j, …, L.length - 1` have been placed into `dst`. -/
def csOffList (B kf : ℕ) (L : List (List ℕ)) (j : ℕ) : List ℕ :=
  (List.range B).map fun k => csBucketStart kf L k + csCntKey kf L j k

@[simp] lemma length_csOffList (B kf : ℕ) (L : List (List ℕ)) (j : ℕ) :
    (csOffList B kf L j).length = B := by
  simp [csOffList]

lemma csOffList_getElem {B kf : ℕ} {L : List (List ℕ)} {j k : ℕ}
    (hk : k < (csOffList B kf L j).length) :
    (csOffList B kf L j)[k]'hk = csBucketStart kf L k + csCntKey kf L j k := by
  simp [csOffList]

lemma sum_take_csCountList (B kf : ℕ) (L : List (List ℕ)) {k : ℕ} (hk : k < B) :
    ((csCountList B kf L L.length).take (k + 1)).sum = csBucketStart kf L (k + 1) := by
  rw [csCountList, ← List.map_take, List.take_range, Nat.min_eq_left (by wr_omega), csBucketStart]
  simp [length_csBucket]

lemma prefixSumList_csCountList (B kf : ℕ) (L : List (List ℕ)) :
    prefixSumList (csCountList B kf L L.length) = csOffList B kf L L.length := by
  refine List.ext_getElem (by simp [prefixSumList]) fun k hk _ => ?_
  simp only [prefixSumList, length_csCountList, List.length_map, List.length_range] at hk
  simp only [prefixSumList, csOffList, List.getElem_map, List.getElem_range, length_csCountList]
  rw [sum_take_csCountList B kf L hk, csBucketStart_succ, length_csBucket]

lemma sum_csCountList {B kf : ℕ} {L : List (List ℕ)}
    (hB : ∀ r ∈ L, r.getD kf 0 < B) : (csCountList B kf L L.length).sum = L.length := by
  cases B with
  | zero =>
    have hnil : L = [] := by
      cases L with
      | nil => rfl
      | cons r _ => exact absurd (hB r (by simp)) (by wr_omega)
    simp [csCountList, hnil]
  | succ B =>
    rw [← List.take_of_length_le (le_of_eq (length_csCountList (B + 1) kf L L.length)),
      sum_take_csCountList (B + 1) kf L (Nat.lt_succ_self B), csBucketStart_eq_length hB]

lemma csOffList_set {B kf : ℕ} {L : List (List ℕ)} {i : ℕ} (hi : i < L.length) :
    (csOffList B kf L (i + 1)).set (L[i].getD kf 0)
      (csBucketStart kf L (L[i].getD kf 0) + csCntKey kf L i (L[i].getD kf 0)) =
      csOffList B kf L i := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.length_set, length_csOffList] at hk
  simp only [List.getElem_set, csOffList, List.getElem_map, List.getElem_range]
  by_cases heq : L[i].getD kf 0 = k
  · subst heq; simp
  · rw [ite_neg' heq, csCntKey_succ hi, ite_neg' heq, Nat.add_zero]

open Classical in
/-- The destination buffer while records `j, …, L.length - 1` have been placed into their sorted
positions; unplaced slots still hold the initial buffer `ys`. -/
noncomputable def csDstList (B kf m : ℕ) (L : List (List ℕ)) (ys : List ℕ) (j : ℕ) : List ℕ :=
  (List.range (L.length * m)).map fun p =>
    if ∃ k < B, csBucketStart kf L k + csCntKey kf L j k ≤ p / m ∧
        p / m < csBucketStart kf L (k + 1) then
      (countSortList B kf L).flatten.getD p 0
    else
      ys.getD p 0

@[simp] lemma length_csDstList (B kf m : ℕ) (L : List (List ℕ)) (ys : List ℕ) (j : ℕ) :
    (csDstList B kf m L ys j).length = L.length * m := by
  simp [csDstList]

lemma csDstList_self (B kf m : ℕ) (L : List (List ℕ)) {ys : List ℕ}
    (hys : ys.length = L.length * m) :
    csDstList B kf m L ys L.length = ys := by
  refine List.ext_getElem (by simp [hys]) fun p hp _ => ?_
  simp only [length_csDstList] at hp
  simp only [csDstList, List.getElem_map, List.getElem_range]
  rw [ite_neg']
  · exact List.getD_eq_getElem _ _ (by wr_omega)
  · rintro ⟨k, _, h1, h2⟩
    rw [csBucketStart_succ, length_csBucket] at h2
    wr_omega

private lemma exists_csBucket_block {B kf : ℕ} {L : List (List ℕ)} {q : ℕ}
    (hq : q < csBucketStart kf L B) :
    ∃ k < B, csBucketStart kf L k ≤ q ∧ q < csBucketStart kf L (k + 1) := by
  induction B with
  | zero => simp [csBucketStart] at hq
  | succ B ih =>
    by_cases h : q < csBucketStart kf L B
    · obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, by wr_omega, h1, h2⟩
    · exact ⟨B, by wr_omega, by wr_omega, hq⟩

lemma csDstList_zero {B kf m : ℕ} {L : List (List ℕ)} {ys : List ℕ}
    (hU : Uniform m L) (hB : ∀ r ∈ L, r.getD kf 0 < B) :
    csDstList B kf m L ys 0 = (countSortList B kf L).flatten := by
  have hlen : (countSortList B kf L).flatten.length = L.length * m := by
    rw [(countSortList_uniform hU hB).length_flatten, countSortList_length hB]
  refine List.ext_getElem (by simp [hlen]) fun p hp _ => ?_
  simp only [length_csDstList] at hp
  simp only [csDstList, List.getElem_map, List.getElem_range, csCntKey_zero, Nat.add_zero]
  have hdiv : p / m < csBucketStart kf L B := by
    rw [csBucketStart_eq_length hB]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  rw [ite_pos' (exists_csBucket_block hdiv), List.getD_eq_getElem _ _ (by wr_omega)]

/-- Placing record `i` at its target slot `q = csBucketStart k + csCntKey i k` updates `csDstList`
from `i + 1` to `i`. -/
lemma csDstList_place {B kf m : ℕ} {L : List (List ℕ)} {ys : List ℕ} {i : ℕ}
    (hU : Uniform m L) (hB : ∀ r ∈ L, r.getD kf 0 < B) (hm : 0 < m) (hi : i < L.length) :
    let k := L[i].getD kf 0
    let q := csBucketStart kf L k + csCntKey kf L i k
    let D := csDstList B kf m L ys (i + 1)
    D.take (q * m) ++ ((L.flatten.drop (i * m)).take m ++ D.drop (q * m + m)) =
      csDstList B kf m L ys i := by
  dsimp only
  wr_set k := L[i].getD kf 0 with hk_def
  wr_set q := csBucketStart kf L k + csCntKey kf L i k with hq_def
  wr_set D := csDstList B kf m L ys (i + 1)
  have hUc := countSortList_uniform hU hB
  have hflat : L.flatten.length = L.length * m := hU.length_flatten
  have hflat_c : (countSortList B kf L).flatten.length = L.length * m := by
    rw [hUc.length_flatten, countSortList_length hB]
  have hDlen : D.length = L.length * m := length_csDstList B kf m L ys (i + 1)
  obtain ⟨hq_lt, hq_eq⟩ := countSortList_getElem_of_index (B := B) (kf := kf) hB hi
  change q < (countSortList B kf L).length at hq_lt
  change (countSortList B kf L)[q]'hq_lt = L[i] at hq_eq
  have hq_ltL : q < L.length := by rwa [countSortList_length hB] at hq_lt
  have hqm : q * m + m ≤ L.length * m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hq_ltL
  have hslice : (L.flatten.drop (i * m)).take m = L[i] := hU.slice hi
  have hLi_len : L[i].length = m := hU L[i] (List.getElem_mem hi)
  have hqm_le : q * m ≤ L.length * m := by wr_omega
  have htot : (D.take (q * m) ++ ((L.flatten.drop (i * m)).take m ++ D.drop (q * m + m))).length =
      L.length * m := by
    rw [hslice]
    simp only [List.length_append, List.length_take, List.length_drop, hDlen, hLi_len,
      Nat.min_eq_left hqm_le]
    wr_omega
  have hiff_of_ne : ∀ r : ℕ, r ≠ q →
      ((∃ k' < B, csBucketStart kf L k' + csCntKey kf L (i + 1) k' ≤ r ∧
          r < csBucketStart kf L (k' + 1)) ↔
       (∃ k' < B, csBucketStart kf L k' + csCntKey kf L i k' ≤ r ∧
          r < csBucketStart kf L (k' + 1))) := by
    intro r hr
    constructor <;> rintro ⟨k', hk', ha, hb⟩
    · refine ⟨k', hk', ?_, hb⟩
      have := csCntKey_succ (kf := kf) hi k'
      rw [← hk_def] at this
      split_ifs at this <;> wr_omega
    · refine ⟨k', hk', ?_, hb⟩
      have := csCntKey_succ (kf := kf) hi k'
      rw [← hk_def] at this
      split_ifs at this with heq
      · subst heq; wr_omega
      · wr_omega
  refine List.ext_getElem (by rw [htot, length_csDstList]) fun p hp _ => ?_
  rw [htot] at hp
  simp only [hslice]
  have hleft_len : (D.take (q * m)).length = q * m := by
    simp [hDlen, Nat.min_eq_left hqm_le]
  by_cases h1 : p < q * m
  · rw [List.getElem_append_left (by wr_omega), List.getElem_take]
    simp only [D, csDstList, List.getElem_map, List.getElem_range]
    have hne : p / m ≠ q := by
      intro hdiv
      have := Nat.div_mul_le_self p m
      rw [hdiv] at this; wr_omega
    simp only [hiff_of_ne (p / m) hne]
  · rw [List.getElem_append_right (by wr_omega)]
    simp only [hleft_len]
    by_cases h2 : p < q * m + m
    · have ht : p - q * m < m := by wr_omega
      rw [List.getElem_append_left (by wr_omega)]
      simp only [csDstList, List.getElem_map, List.getElem_range]
      have hdiv : p / m = q := by
        have hp_eq : p = (p - q * m) + m * q := by rw [Nat.mul_comm m q]; wr_omega
        rw [hp_eq, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ht, Nat.zero_add]
      have hk_lt : k < B := hB L[i] (List.getElem_mem hi)
      have hcnt_lt : csCntKey kf L i k < (csBucket kf k L).length :=
        (csBucket_getElem_cntKey (kf := kf) hi).1
      have hcond : ∃ k' < B, csBucketStart kf L k' + csCntKey kf L i k' ≤ p / m ∧
          p / m < csBucketStart kf L (k' + 1) :=
        ⟨k, hk_lt, by rw [hdiv, hq_def], by rw [hdiv, hq_def, csBucketStart_succ]; wr_omega⟩
      rw [ite_pos' hcond, List.getD_eq_getElem _ _ (by wr_omega)]
      have hidx : q * m + (p - q * m) = p := by wr_omega
      have hget := hUc.getElem_flatten hq_lt ht (by wr_omega)
      have hget' : (countSortList B kf L).flatten[p]'(by wr_omega) =
          L[i][p - q * m]'(by wr_omega) := by
        have hlen_c : (countSortList B kf L)[q].length = m := hUc _ (List.getElem_mem hq_lt)
        have hstep1 : (countSortList B kf L).flatten[p]'(by wr_omega) =
            (countSortList B kf L).flatten[q * m + (p - q * m)]'(by wr_omega) := by
          congr 1; wr_omega
        exact hstep1.trans (hget.trans (List.getElem_of_eq hq_eq (by wr_omega)))
      exact hget'.symm
    · rw [List.getElem_append_right (by wr_omega)]
      simp only [hLi_len, List.getElem_drop]
      have hidx : q * m + m + (p - q * m - m) = p := by wr_omega
      simp only [hidx, D, csDstList, List.getElem_map, List.getElem_range]
      have hne : p / m ≠ q := by
        intro hdiv
        have := Nat.lt_div_mul_add (a := p) hm
        rw [hdiv] at this; wr_omega
      simp only [hiff_of_ne (p / m) hne]

/-- Scatter `n` records of width `m` from `src` into `dst` backwards using prefix sums `cnt`. -/
wram_def csFill (copySliceP : ℕ) (src, n, m, kf, cnt, dst) {
  j := n
  off := n * m
  while j {
    j := j - 1
    off := off - m
    k := mem[src + off + kf]
    q := mem[cnt + k] - 1
    mem[cnt + k] := q
    x := copySliceP(src, off, dst, q * m, m)
  }
  return 0
}

/-- Specification of `csFill`: scatters `L` into `dst` (starting from any buffer `ys` of length
`L.length * m`), producing `(countSortList B kf L).flatten`. -/
def csFillSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) where
  pre := fun (B, m, kf, L, ys) args => ⨆ (src : ℕ) (cnt : ℕ) (dst : ℕ),
    ⌜args = [src, L.length, m, kf, cnt, dst] ∧ Uniform m L ∧ 0 < m ∧ kf < m ∧
      (∀ r ∈ L, r.getD kf 0 < B) ∧ ys.length = L.length * m ∧
      L.length * m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src L.flatten * Assn.list cnt (csOffList B kf L L.length) * Assn.list dst ys
  post := fun (B, m, kf, L, _) args v => ⨆ (src : ℕ) (cnt : ℕ) (dst : ℕ),
    ⌜args = [src, L.length, m, kf, cnt, dst] ∧ v = 0⌝ *
      Assn.list src L.flatten * Assn.list cnt (csOffList B kf L 0) *
      Assn.list dst (countSortList B kf L).flatten

theorem csFill_meets {w : ℕ} {p : Program} {f copySliceP : ℕ}
    (hp : p.procs[f]? = some (csFill copySliceP))
    (hcs : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((csFillSpec w).withCost fun x _ => (21 * x.2.1 + 75) * x.2.2.2.1.length + 30) := by
  sep_enter ⟨B, m, kf, L, ys⟩ with hU hm hkf hB hys hfit hw1
  sep_apply (congrArg (Assn.list dst) (csDstList_self B kf m L hys)).symm
  have hflat : L.flatten.length = L.length * m := hU.length_flatten
  sep_run
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) => (⟨[src, L.length, m, kf, cnt, dst, st.1, st.1 * m,
      st.2.1, st.2.2.1, st.2.2.2], st.1 ≤ L.length,
      (21 * m + 75) * st.1 + 10,
      [Assn.list src L.flatten, Assn.list cnt (csOffList B kf L st.1),
       Assn.list dst (csDstList B kf m L ys st.1)]⟩ : SInv))
    (fun st => st.1) from (L.length, 0, 0, 0) with ⟨j, k, q, x⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by wr_omega⟩
    have hi : i < L.length := by wr_omega
    have hkf_lt : i * m + kf < L.flatten.length := by
      rw [hflat]
      have : i * m + m ≤ L.length * m := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hi
      wr_omega
    have hk_eq : L.flatten[i * m + kf]'hkf_lt = L[i].getD kf 0 :=
      (hU.getD_key 0 hi hkf hkf_lt).symm
    have hk_lt : L.flatten[i * m + kf]'hkf_lt < B := by
      rw [hk_eq]; exact hB L[i] (List.getElem_mem hi)
    have hol := length_csOffList B kf L (i + 1)
    have hdl := length_csDstList B kf m L ys (i + 1)
    have hoff_sub : (i + 1) * m - m = i * m := by rw [Nat.succ_mul]; wr_omega
    have hO : (csOffList B kf L (i + 1))[L.flatten[i * m + kf]'hkf_lt]'(by wr_omega) =
        csBucketStart kf L (L[i].getD kf 0) + csCntKey kf L i (L[i].getD kf 0) + 1 := by
      rw [csOffList_getElem, hk_eq, csCntKey_succ hi, ite_pos' rfl, Nat.add_assoc]
    obtain ⟨hq_lt, _⟩ := countSortList_getElem_of_index (B := B) (kf := kf) hB hi
    have hq_ltL : csBucketStart kf L (L[i].getD kf 0) + csCntKey kf L i (L[i].getD kf 0) <
        L.length := by
      rwa [countSortList_length hB] at hq_lt
    have hqm_le : (csBucketStart kf L (L[i].getD kf 0) + csCntKey kf L i (L[i].getD kf 0)) * m + m ≤
        L.length * m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hq_ltL
    have him_le : i * m + m ≤ L.length * m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hi
    sep_words
    sep_step
    sep_step
    rw [hoff_sub] at hoff; subst hoff
    sep_step
    subst k_1
    sep_step
    sep_step
    rw [hq_1, hO, Nat.add_sub_cancel]
    sep_run
    · rw [hk_eq]; exact csOffList_set hi
    · exact csDstList_place hU hB hm hi
  · sep_run
    exact csDstList_zero hU hB

/-! ## Step 3: Full linear-time counting sort (`countSortRec`) -/

/-- Stable counting sort of `n` records of width `m` at `src` by key field `kf` (with keys `< B`)
into `dst`, using scratch array `cnt` of length `B`. -/
wram_def countSortRec (fillP cntP preP fillRecP : ℕ) (src, n, m, kf, B, cnt, dst) {
  x := fillP(cnt, B, 0)
  x := cntP(src, n, m, kf, cnt)
  x := preP(cnt, B)
  x := fillRecP(src, n, m, kf, cnt, dst)
  return 0
}

/-- Specification of `countSortRec`: stably sorts `L` by field `kf` (with keys `< B`) into `dst`,
preserving `src` and leaving `cnt` with length `B` (`csOffList B kf L 0`). -/
def countSortRecSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ × List ℕ) where
  pre := fun (B, m, kf, L, ys, cs) args => ⨆ (src : ℕ) (cnt : ℕ) (dst : ℕ),
    ⌜args = [src, L.length, m, kf, B, cnt, dst] ∧ Uniform m L ∧ 0 < m ∧ kf < m ∧
      (∀ r ∈ L, r.getD kf 0 < B) ∧ ys.length = L.length * m ∧ cs.length = B ∧
      L.length * m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src L.flatten * Assn.list cnt cs * Assn.list dst ys
  post := fun (B, m, kf, L, _, _) args v => ⨆ (src : ℕ) (cnt : ℕ) (dst : ℕ),
    ⌜args = [src, L.length, m, kf, B, cnt, dst] ∧ v = 0⌝ *
      Assn.list src L.flatten * Assn.list cnt (csOffList B kf L 0) *
      Assn.list dst (countSortList B kf L).flatten

/-- Explicit cost of `countSortRec`. -/
def countSortRecCost (B m n : ℕ) : ℕ := (21 * m + 120) * n + 36 * B + 120

theorem countSortRec_meets {w : ℕ} {p : Program} {f fillP cntP preP fillRecP : ℕ}
    (hp : p.procs[f]? = some (countSortRec fillP cntP preP fillRecP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcnt : Meets w p cntP ((csCountSpec w).withCost fun x _ => 45 * x.2.2.2.length + 25))
    (hpre : Meets w p preP ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15))
    (hfrec : Meets w p fillRecP
      ((csFillSpec w).withCost fun x _ => (21 * x.2.1 + 75) * x.2.2.2.1.length + 30)) :
    Meets w p f ((countSortRecSpec w).withCost fun x _ =>
      countSortRecCost x.1 x.2.1 x.2.2.2.1.length) := by
  sep_enter ⟨B, m, kf, L, ys, cs⟩ with hU hm hkf hB hys hcs hfit hw1
  have hsum : (csCountList cs.length kf L L.length).sum = L.length := by
    rw [hcs]; exact sum_csCountList hB
  have hcl : (csCountList cs.length kf L L.length).length = B := by
    rw [length_csCountList, hcs]
  sep_words
  sep_step
  sep_step
  sep_step
  rw [prefixSumList_csCountList cs.length kf L, hcs]
  sep_step
  sep_run
  simp only [countSortRecCost, length_csCountList]; push_cast; wr_nlinarith

/-! ## Module -/

/-- The counting-sort module. Calls `fill`, `prefixSums`, and `copySlice` of `arrayMod`. -/
def countSortMod : Module String := ⟨[
  ("csCount", fun _ => csCount),
  ("csFill", fun idx => csFill (idx "copySlice")),
  ("countSortRec", fun idx =>
    countSortRec (idx "fill") (idx "csCount") (idx "prefixSums") (idx "csFill"))
]⟩

end MinorDecomp
