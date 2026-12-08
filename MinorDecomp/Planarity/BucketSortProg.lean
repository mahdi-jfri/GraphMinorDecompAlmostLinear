module

public import MinorDecomp.Planarity.DfsMath
public import WordRAM.Std.Array
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time bucket grouping and outgoing-edge sorting

This file implements a general stable counting/bucket grouping procedure `bucketGroup` on the
word RAM in `O(m + K)` time, and uses two passes of it (`sortOutEdges`) to sort all outgoing
edges of a DFS forest by Brandes' nesting depth in `O(n + m)` time:

1. Pass 1 (`key = nestingDepth`, `K = 2 * n`): sorts `0, …, m - 1` into `byDepth`, a permutation
   of `List.range m` in non-decreasing order of `nestingDepth`.
2. Pass 2 (`key = edgeSrc`, `K = n`): stably groups `byDepth` by `edgeSrc` into CSR arrays
   `(outOff, outEdges)` so that for every vertex `u < n`, the slice
   `outEdges[outOff[u] .. outOff[u+1] - 1]` contains all outgoing edges of `u` once, in
   non-decreasing order of `nestingDepth`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

/-! ## Pure list model of stable bucket grouping -/

/-- Elements of `perm` whose key equals `k`, preserving their order in `perm`. -/
def bucket (perm key : List ℕ) (k : ℕ) : List ℕ :=
  perm.filter fun x => key.getD x 0 == k

/-- Number of elements among the first `i` of `perm` whose key equals `k`. -/
def bcnt (perm key : List ℕ) (i k : ℕ) : ℕ :=
  ((perm.take i).filter fun x => key.getD x 0 == k).length

/-- The count array after `i` steps: entry `0` is `0`, and entry `k + 1` is `bcnt perm key i k`. -/
def bcountList (perm key : List ℕ) (K i : ℕ) : List ℕ :=
  0 :: (List.range K).map (bcnt perm key i)

/-- The starting offset of bucket `k`: sum of sizes of buckets `0, …, k - 1`. -/
def bstart (perm key : List ℕ) (k : ℕ) : ℕ :=
  start (bucket perm key) k

/-- Offsets array `[bstart 0, …, bstart K]` (length `K + 1`). -/
def boffsets (perm key : List ℕ) (K : ℕ) : List ℕ :=
  offsets K (bucket perm key)

/-- Concatenation of buckets `0, …, K - 1` (length `perm.length` when all keys are `< K`). -/
def btargets (perm key : List ℕ) (K : ℕ) : List ℕ :=
  targets K (bucket perm key)

/-- Position array after scattering the first `i` elements of `perm`. -/
def bposList (perm key : List ℕ) (K i : ℕ) : List ℕ :=
  (List.range (K + 1)).map fun k => bstart perm key k + bcnt perm key i k

/-- Output array after scattering the first `i` elements of `perm` into initial buffer `out0`. -/
def bscatter (perm key out0 : List ℕ) : ℕ → List ℕ
  | 0 => out0
  | i + 1 =>
    let x := perm.getD i 0
    let k := key.getD x 0
    (bscatter perm key out0 i).set (bstart perm key k + bcnt perm key i k) x

theorem length_bcountList (perm key : List ℕ) (K i : ℕ) :
    (bcountList perm key K i).length = K + 1 := by
  simp [bcountList]

theorem length_bposList (perm key : List ℕ) (K i : ℕ) :
    (bposList perm key K i).length = K + 1 := by
  simp [bposList]

theorem length_bscatter (perm key out0 : List ℕ) (i : ℕ) :
    (bscatter perm key out0 i).length = out0.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [bscatter, ih]

theorem bcountList_zero (perm key : List ℕ) (K : ℕ) :
    bcountList perm key K 0 = List.replicate (K + 1) 0 := by
  simp only [bcountList]
  rw [List.replicate_succ]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp [bcnt]

theorem bcnt_succ {perm key : List ℕ} {i : ℕ} (hi : i < perm.length) (k : ℕ) :
    bcnt perm key (i + 1) k =
      bcnt perm key i k + if key.getD (perm.getD i 0) 0 = k then 1 else 0 := by
  simp only [bcnt, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filter_append, List.length_append, List.getD_eq_getElem _ _ hi]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : key.getD perm[i] 0 = k
  · rw [beq_iff_eq.mpr h]; simp only [h, ↓reduceIte, List.length_singleton]
  · rw [beq_false_of_ne h]; simp only [h, ↓reduceIte]; rfl

theorem bcnt_le (perm key : List ℕ) (i k : ℕ) : bcnt perm key i k ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem bcnt_mono (perm key : List ℕ) {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    bcnt perm key i k ≤ bcnt perm key j k :=
  ((List.take_sublist_take_left h).filter _).length_le

theorem bcnt_end (perm key : List ℕ) (k : ℕ) :
    bcnt perm key perm.length k = (bucket perm key k).length := by
  simp [bcnt, bucket]

/-- One counting step updates `bcountList perm key K i` at index `key[perm[i]] + 1`. -/
theorem bcountList_set {perm key : List ℕ} {K i : ℕ} (hi : i < perm.length)
    (_hk : key.getD (perm.getD i 0) 0 < K) :
    (bcountList perm key K i).set (key.getD (perm.getD i 0) 0 + 1)
      ((bcountList perm key K i).getD (key.getD (perm.getD i 0) 0 + 1) 0 + 1) =
    bcountList perm key K (i + 1) := by
  wr_set k := key.getD (perm.getD i 0) 0
  apply List.ext_getElem
  · simp [length_bcountList]
  · intro j hj _
    rw [List.length_set, length_bcountList] at hj
    by_cases hjk : j = k + 1
    · subst hjk
      rw [List.getElem_set_self, List.getD_eq_getElem _ _ (by rw [length_bcountList]; wr_omega)]
      simp only [bcountList, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rw [bcnt_succ hi k, show key.getD (perm.getD i 0) 0 = k from rfl]
      simp only [↓reduceIte]
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      rcases j with _ | j
      · simp [bcountList]
      · simp only [bcountList, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        rw [bcnt_succ hi j, show key.getD (perm.getD i 0) 0 = k from rfl]
        have hne : k ≠ j := by wr_omega
        simp [hne]

/-- The sum of all bucket sizes equals `perm.length` when every key is `< K`. -/
theorem bstart_K {perm key : List ℕ} {K : ℕ} (hK : ∀ x ∈ perm, key.getD x 0 < K) :
    bstart perm key K = perm.length := by
  induction perm with
  | nil =>
    simp only [bstart, start, bucket, List.filter_nil, List.length_nil]
    apply List.sum_eq_zero
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | cons a as ih =>
    have ha : key.getD a 0 < K := hK a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, key.getD x 0 < K := fun x hx => hK x (List.mem_cons_of_mem _ hx)
    have hstep : ∀ u, (bucket (a :: as) key u).length =
        (if key.getD a 0 = u then 1 else 0) + (bucket as key u).length := by
      intro u
      simp only [bucket, List.filter_cons]
      by_cases h : key.getD a 0 = u
      · rw [beq_iff_eq.mpr h]; simp only [h, ↓reduceIte, List.length_cons]; wr_omega
      · rw [beq_false_of_ne h]; simp only [h, ↓reduceIte, Nat.zero_add]; rfl
    simp only [bstart, start]
    simp_rw [hstep]
    rw [List.sum_map_add]
    have hsingle : ((List.range K).map fun u => if key.getD a 0 = u then 1 else 0).sum = 1 := by
      clear * - ha
      induction K with
      | zero => wr_omega
      | succ K ihK =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · rw [ihK hlt, ite_eq_right (by wr_omega)]
        · rw [heq]
          have h0 : ((List.range K).map fun u => if K = u then 1 else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            simp only [List.mem_map, List.mem_range] at hx
            obtain ⟨u, hu, rfl⟩ := hx
            simp [show K ≠ u by wr_omega]
          rw [h0]; simp
    rw [hsingle]
    have hih := ih has
    simp only [bstart, start] at hih
    rw [hih, List.length_cons]
    wr_omega

theorem length_btargets {perm key : List ℕ} {K : ℕ} (hK : ∀ x ∈ perm, key.getD x 0 < K) :
    (btargets perm key K).length = perm.length := by
  rw [btargets, length_targets, ← bstart, bstart_K hK]

/-- Prefix sums of `bcountList perm key K perm.length` equal `boffsets perm key K`. -/
theorem prefixSumList_bcountList (perm key : List ℕ) (K : ℕ) :
    prefixSumList (bcountList perm key K perm.length) = boffsets perm key K := by
  apply List.ext_getElem
  · rw [length_prefixSumList, length_bcountList, boffsets, length_offsets]
  · intro j hj _
    rw [length_prefixSumList, length_bcountList] at hj
    rw [getElem_prefixSumList (by rw [length_prefixSumList, length_bcountList]; exact hj)]
    simp only [boffsets, offsets, List.getElem_map, List.getElem_range]
    -- Show `((bcountList perm key K perm.length).take (j + 1)).sum = start (bucket perm key) j`
    have htake : (bcountList perm key K perm.length).take (j + 1) =
        0 :: (List.range j).map (fun k => (bucket perm key k).length) := by
      simp only [bcountList, List.take_succ_cons]
      congr 1
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by wr_omega)]
      apply List.map_congr_left
      intro k _
      exact bcnt_end perm key k
    rw [htake, List.sum_cons, Nat.zero_add]
    rfl

theorem bposList_zero (perm key : List ℕ) (K : ℕ) :
    bposList perm key K 0 = boffsets perm key K := by
  apply List.ext_getElem
  · simp [bposList, boffsets, length_offsets]
  · intro j hj _
    simp only [bposList, List.getElem_map, List.getElem_range, bcnt, List.take_zero,
      List.filter_nil, List.length_nil, Nat.add_zero, boffsets, offsets, bstart]

theorem bposList_set {perm key : List ℕ} {K i : ℕ} (hi : i < perm.length)
    (_hk : key.getD (perm.getD i 0) 0 < K) :
    (bposList perm key K i).set (key.getD (perm.getD i 0) 0)
      ((bposList perm key K i).getD (key.getD (perm.getD i 0) 0) 0 + 1) =
    bposList perm key K (i + 1) := by
  wr_set k := key.getD (perm.getD i 0) 0
  apply List.ext_getElem
  · simp [length_bposList]
  · intro j hj _
    rw [List.length_set, length_bposList] at hj
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem_set_self, List.getD_eq_getElem _ _ (by rw [length_bposList]; wr_omega)]
      simp only [bposList, List.getElem_map, List.getElem_range]
      rw [bcnt_succ hi k, show key.getD (perm.getD i 0) 0 = k from rfl]
      simp [Nat.add_assoc]
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      simp only [bposList, List.getElem_map, List.getElem_range]
      rw [bcnt_succ hi j, show key.getD (perm.getD i 0) 0 = k from rfl]
      have hne : k ≠ j := fun h => hjk h.symm
      simp [hne]

/-- Scatter invariant: after `i` steps, every element placed in bucket `k` at offset `r < bcnt i k`
equals the `r`-th element of `(perm.take i).filter (key = k)`. -/
theorem bscatter_getElem_of_lt {perm key out0 : List ℕ} {K : ℕ}
    (hK : ∀ x ∈ perm, key.getD x 0 < K) (hout : out0.length = perm.length) :
    ∀ i ≤ perm.length, ∀ k < K, ∀ r < bcnt perm key i k,
      (bscatter perm key out0 i).getD (bstart perm key k + r) 0 =
        ((perm.take i).filter fun x => key.getD x 0 == k).getD r 0 := by
  intro i
  induction i with
  | zero =>
    intro _ k _ r hr
    simp [bcnt] at hr
  | succ i ih =>
    intro hi k hk r hr
    have hi_lt : i < perm.length := by wr_omega
    wr_set x := perm.getD i 0
    wr_set kx := key.getD x 0
    have hkx : kx < K := hK x (by show perm.getD i 0 ∈ perm; rw [List.getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt)
    have hpos_lt : bstart perm key kx + bcnt perm key i kx < perm.length := by
      have h1 : bcnt perm key i kx < (bucket perm key kx).length := by
        have hlt := bcnt_succ (key := key) hi_lt kx
        rw [show key.getD (perm.getD i 0) 0 = kx from rfl] at hlt
        simp only [↓reduceIte] at hlt
        have hle := bcnt_mono perm key (show i + 1 ≤ perm.length by wr_omega) kx
        rw [bcnt_end] at hle
        wr_omega
      have h2 := start_mono (bucket perm key) (show kx + 1 ≤ K by wr_omega)
      rw [start_succ] at h2
      have h3 := bstart_K hK
      simp only [bstart] at h3 ⊢
      wr_omega
    have hlen_i : (bscatter perm key out0 i).length = perm.length := by
      rw [length_bscatter, hout]
    have htake_succ : (perm.take (i + 1)).filter (fun y => key.getD y 0 == k) =
        ((perm.take i).filter (fun y => key.getD y 0 == k)) ++
          if kx = k then [x] else [] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some, List.filter_append]
      congr 1
      have hx_eq : perm[i]'hi_lt = x := (List.getD_eq_getElem _ _ hi_lt).symm
      rw [hx_eq, List.filter_cons, List.filter_nil, show key.getD x 0 = kx from rfl]
      by_cases h : kx = k
      · rw [beq_iff_eq.mpr h]; simp [h]
      · rw [beq_false_of_ne h]; simp [h]
    simp only [bscatter]
    by_cases heq : bstart perm key k + r = bstart perm key kx + bcnt perm key i kx
    · -- Must have `k = kx` and `r = bcnt perm key i kx` because buckets are disjoint intervals.
      have hkkx : k = kx := by
        by_contra hne
        have hr_lt : r < (bucket perm key k).length := by
          have hle := bcnt_mono perm key hi k
          rw [bcnt_end] at hle; wr_omega
        have hbc_lt : bcnt perm key i kx < (bucket perm key kx).length := by
          have hlt := bcnt_succ (key := key) hi_lt kx
          rw [show key.getD (perm.getD i 0) 0 = kx from rfl] at hlt
          simp only [↓reduceIte] at hlt
          have hle := bcnt_mono perm key hi kx
          rw [bcnt_end] at hle; wr_omega
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hm := start_mono (bucket perm key) (show k + 1 ≤ kx by wr_omega)
          rw [start_succ] at hm; simp only [bstart] at heq; wr_omega
        · have hm := start_mono (bucket perm key) (show kx + 1 ≤ k by wr_omega)
          rw [start_succ] at hm; simp only [bstart] at heq; wr_omega
      subst hkkx
      have hr_eq : r = bcnt perm key i kx := by wr_omega
      subst hr_eq
      have hset_self : ((bscatter perm key out0 i).set (bstart perm key kx + bcnt perm key i kx) x).getD
          (bstart perm key kx + bcnt perm key i kx) 0 = x := by
        simp [List.getD_eq_getElem?_getD, show bstart perm key kx + bcnt perm key i kx < (bscatter perm key out0 i).length by wr_omega]
      rw [hset_self, htake_succ]
      simp only [↓reduceIte]
      rw [List.getD_append_right _ _ _ _ (by simp [bcnt])]
      simp [bcnt]
    · have hset_ne : ((bscatter perm key out0 i).set (bstart perm key kx + bcnt perm key i kx) x).getD
          (bstart perm key k + r) 0 = (bscatter perm key out0 i).getD (bstart perm key k + r) 0 := by
        simp [List.getD_eq_getElem?_getD, Ne.symm heq]
      rw [hset_ne, htake_succ]
      have hr_lt_i : r < bcnt perm key i k := by
        by_cases hkkx : kx = k
        · subst hkkx
          have hbc := bcnt_succ (key := key) hi_lt kx
          rw [show key.getD (perm.getD i 0) 0 = kx from rfl] at hbc
          simp only [↓reduceIte] at hbc
          have hrne : r ≠ bcnt perm key i kx := fun h => heq (by rw [h])
          wr_omega
        · have hbc := bcnt_succ (key := key) hi_lt k
          rw [show key.getD (perm.getD i 0) 0 = kx from rfl] at hbc
          simp only [hkkx, ↓reduceIte, Nat.add_zero] at hbc
          wr_omega
      rw [ih (by wr_omega) k hk r hr_lt_i]
      rw [List.getD_append _ _ _ _ hr_lt_i]

/-- After scattering all `perm.length` elements, `bscatter` equals `btargets perm key K`. -/
theorem bscatter_end {perm key out0 : List ℕ} {K : ℕ}
    (hK : ∀ x ∈ perm, key.getD x 0 < K) (hout : out0.length = perm.length) :
    bscatter perm key out0 perm.length = btargets perm key K := by
  apply List.ext_getElem
  · rw [length_bscatter, hout, length_btargets hK]
  · intro idx hidx _
    rw [length_bscatter, hout] at hidx
    -- Locate the unique bucket `k < K` containing index `idx`.
    have hex : ∃ k < K, bstart perm key k ≤ idx ∧ idx < bstart perm key (k + 1) := by
      have hidx' : idx < bstart perm key K := by rw [bstart_K hK]; exact hidx
      clear * - hidx'
      induction K with
      | zero => simp [bstart, start] at hidx'
      | succ K ih =>
        by_cases h : idx < bstart perm key K
        · obtain ⟨k, hk, h1, h2⟩ := ih h
          exact ⟨k, by wr_omega, h1, h2⟩
        · exact ⟨K, Nat.lt_succ_self K, by wr_omega, hidx'⟩
    obtain ⟨k, hk, hlo, hhi⟩ := hex
    wr_set r := idx - bstart perm key k
    have hidx_eq : idx = bstart perm key k + r := by wr_omega
    have hr_lt : r < (bucket perm key k).length := by
      have hs : bstart perm key (k + 1) = bstart perm key k + (bucket perm key k).length :=
        start_succ (bucket perm key) k
      wr_omega
    have h1 := bscatter_getElem_of_lt hK hout perm.length le_rfl k hk r (by rw [bcnt_end]; exact hr_lt)
    have h2 := targets_getD (n := K) (G := bucket perm key) hk hr_lt
    simp only [List.take_length] at h1
    rw [← List.getD_eq_getElem _ 0 (by rw [length_bscatter, hout]; exact hidx),
      ← List.getD_eq_getElem _ 0 (by rw [length_btargets hK]; exact hidx),
      hidx_eq, h1]
    exact h2.symm

/-- `btargets perm key K` is a permutation of `perm` when all keys are `< K`. -/
theorem btargets_perm {perm key : List ℕ} {K : ℕ} (hK : ∀ x ∈ perm, key.getD x 0 < K) :
    (btargets perm key K).Perm perm := by
  induction perm with
  | nil =>
    have hnil : btargets [] key K = [] := by
      apply List.eq_nil_of_length_eq_zero
      exact length_btargets hK
    rw [hnil]
  | cons a as ih =>
    have ha : key.getD a 0 < K := hK a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, key.getD x 0 < K := fun x hx => hK x (List.mem_cons_of_mem _ hx)
    -- Show `btargets (a :: as) key K` has `a` inserted into bucket `key.getD a 0`.
    have hperm_step : (btargets (a :: as) key K).Perm (a :: btargets as key K) := by
      have hsplit : ∀ n, key.getD a 0 < n →
          (targets n (bucket (a :: as) key)).Perm (a :: targets n (bucket as key)) := by
        intro n hn
        induction n with
        | zero => wr_omega
        | succ n ihn =>
          rw [targets_succ, targets_succ]
          by_cases hkn : key.getD a 0 = n
          · have hleft : targets n (bucket (a :: as) key) = targets n (bucket as key) := by
              simp only [targets]
              apply List.flatMap_congr
              intro u hu
              have hun : u < n := List.mem_range.mp hu
              simp only [bucket, List.filter_cons]
              have hne : (key.getD a 0 == u) = false := beq_false_of_ne (by wr_omega)
              rw [hne]; rfl
            have hbucket : bucket (a :: as) key n = a :: bucket as key n := by
              simp only [bucket, List.filter_cons]
              rw [beq_iff_eq.mpr hkn]; rfl
            rw [hleft, hbucket]
            exact List.perm_middle
          · have hbucket : bucket (a :: as) key n = bucket as key n := by
              simp only [bucket, List.filter_cons]
              have hne : (key.getD a 0 == n) = false := beq_false_of_ne hkn
              rw [hne]; rfl
            rw [hbucket]
            exact (ihn (by wr_omega)).append_right _
      exact hsplit K ha
    exact hperm_step.trans ((ih has).cons a)

/-- `btargets perm key K` is sorted in non-decreasing order of `key`. -/
theorem btargets_pairwise_le (perm key : List ℕ) (K : ℕ) :
    (btargets perm key K).Pairwise fun x y => key.getD x 0 ≤ key.getD y 0 := by
  simp only [btargets, targets]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · have hall : ∀ x ∈ bucket perm key K, key.getD x 0 = K := fun x hx => by
        simp only [bucket, List.mem_filter, beq_iff_eq] at hx; exact hx.2
      generalize bucket perm key K = l at hall ⊢
      induction l with
      | nil => simp
      | cons a as iha =>
        refine List.pairwise_cons.mpr ⟨fun b hb => ?_, iha (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩
        rw [hall a (List.mem_cons_self ..), hall b (List.mem_cons_of_mem _ hb)]
    · intro x hx y hy
      simp only [List.mem_flatMap, List.mem_range, bucket, List.mem_filter, beq_iff_eq] at hx hy
      obtain ⟨k, hk, _, hkx⟩ := hx
      rw [hkx, hy.2]; wr_omega

/-- Stability: every bucket `bucket (btargets perm key K) key2 u` preserves the relative order
of `btargets perm key K`, hence is sorted by `key`. -/
theorem bucket_btargets_pairwise_le (perm key key2 : List ℕ) (K u : ℕ) :
    (bucket (btargets perm key K) key2 u).Pairwise fun x y => key.getD x 0 ≤ key.getD y 0 :=
  (btargets_pairwise_le perm key K).sublist (List.filter_sublist)

/-! ## Word-RAM procedures -/

theorem length_boffsets (perm key : List ℕ) (K : ℕ) :
    (boffsets perm key K).length = K + 1 :=
  length_offsets K (bucket perm key)

attribute [sep_len] length_bcountList length_bposList length_bscatter length_offsets length_targets
  length_boffsets

/-! ### Filling `0, …, n - 1` -/

wram_def fillRange (a, n) {
  for i in 0 .. n {
    mem[a + i] := i
  }
  return 0
}

/-- `fillRange` writes `0, …, n - 1` over a list of length `n` at `a`. -/
def fillRangeSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ (a : ℕ), ⌜args = [a, xs.length] ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post xs args v := ⨆ (a : ℕ), ⌜args = [a, xs.length] ∧ v = 0⌝ * Assn.list a (List.range xs.length)

theorem fillRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillRange) :
    Meets w p f ((fillRangeSpec w).withCost fun xs _ => 15 * xs.length + 12) := by
  sep_enter xs
  sep_for fun i => ⟨[a, xs.length, i], i ≤ xs.length, 6 * (xs.length - i) + 2,
    [Assn.list a ((List.range xs.length).take i ++ xs.drop i)]⟩
  · sep_run
    exact set_take_append_drop (by simpa using hhi) (by simp) (by simp)
  · sep_run

/-! ### Counting pass -/

wram_def bcount (perm, key, cnt, m) {
  for i in 0 .. m {
    x := mem[perm + i]
    k := mem[key + x]
    c := mem[cnt + k + 1]
    mem[cnt + k + 1] := c + 1
  }
  return 0
}

/-- Counting pass: counts keys `key[perm[i]] < K` into `cnt[1 .. K]`. -/
def bcountSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (ps, ks, K) args => ⨆ (pAddr : ℕ) (kAddr : ℕ) (cAddr : ℕ),
    ⌜args = [pAddr, kAddr, cAddr, ps.length] ∧
      (∀ x ∈ ps, x < ks.length ∧ ks.getD x 0 < K) ∧
      ps.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pAddr ps * Assn.list kAddr ks * Assn.list cAddr (List.replicate (K + 1) 0)
  post := fun (ps, ks, K) args v => ⨆ (pAddr : ℕ) (kAddr : ℕ) (cAddr : ℕ),
    ⌜args = [pAddr, kAddr, cAddr, ps.length] ∧ v = 0⌝ *
    Assn.list pAddr ps * Assn.list kAddr ks * Assn.list cAddr (bcountList ps ks K ps.length)

theorem bcount_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bcount) :
    Meets w p f ((bcountSpec w).withCost fun x _ => 45 * x.1.length + 15) := by
  sep_enter ⟨ps, ks, K⟩ with hkeys hmlt hw
  sep_apply (congrArg (Assn.list cAddr) (bcountList_zero ps ks K)).symm
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[pAddr, kAddr, cAddr, ps.length, i, t.1, t.2.1, t.2.2],
      i ≤ ps.length, 36 * (ps.length - i) + 2,
      [Assn.list pAddr ps, Assn.list kAddr ks, Assn.list cAddr (bcountList ps ks K i)]⟩)
    with ⟨x0, k0, c0⟩
  · have hx_mem : ps[i]'hhi ∈ ps := List.getElem_mem hhi
    have ⟨hx_lt, hk_lt⟩ := hkeys _ hx_mem
    rw [List.getD_eq_getElem _ _ hx_lt] at hk_lt
    have hkx_eq : ks[ps[i]'hhi]'hx_lt = ks.getD (ps.getD i 0) 0 := by
      rw [List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ hx_lt]
    have hclen : (bcountList ps ks K i).length = K + 1 := length_bcountList ps ks K i
    have hc_le : (bcountList ps ks K i)[ks[ps[i]'hhi]'hx_lt + 1]'(by wr_omega) < ps.length := by
      simp only [bcountList, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      have := bcnt_le ps ks i (ks[ps[i]'hhi]'hx_lt)
      wr_omega
    sep_run
    rw [hc, ← List.getD_eq_getElem _ 0, hk, hkx_eq]
    exact bcountList_set hhi (by rw [← hkx_eq]; exact hk_lt)
  · sep_run

/-! ### Scatter pass -/

wram_def bscatterProc (perm, key, pos, out, m) {
  for i in 0 .. m {
    x := mem[perm + i]
    k := mem[key + x]
    p := mem[pos + k]
    mem[out + p] := x
    mem[pos + k] := p + 1
  }
  return 0
}

/-- Stable scatter pass: places each `x = perm[i]` at `out[pos[key[x]]]` and increments
`pos[key[x]]`. -/
def bscatterSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (ps, ks, out0, K) args => ⨆ (pAddr : ℕ) (kAddr : ℕ) (posAddr : ℕ) (oAddr : ℕ),
    ⌜args = [pAddr, kAddr, posAddr, oAddr, ps.length] ∧
      out0.length = ps.length ∧
      (∀ x ∈ ps, x < ks.length ∧ ks.getD x 0 < K) ∧
      ps.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pAddr ps * Assn.list kAddr ks * Assn.list posAddr (boffsets ps ks K) *
      Assn.list oAddr out0
  post := fun (ps, ks, _, K) args v => ⨆ (pAddr : ℕ) (kAddr : ℕ) (posAddr : ℕ) (oAddr : ℕ),
    ⌜args = [pAddr, kAddr, posAddr, oAddr, ps.length] ∧ v = 0⌝ *
    Assn.list pAddr ps * Assn.list kAddr ks * Assn.list posAddr (bposList ps ks K ps.length) *
      Assn.list oAddr (btargets ps ks K)

theorem bscatterProc_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bscatterProc) :
    Meets w p f ((bscatterSpec w).withCost fun x _ => 55 * x.1.length + 15) := by
  sep_enter ⟨ps, ks, out0, K⟩ with hout hkeys hmlt hw
  sep_apply (congrArg (Assn.list posAddr) (bposList_zero ps ks K)).symm
  have hK : ∀ x ∈ ps, ks.getD x 0 < K := fun x hx => (hkeys x hx).2
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[pAddr, kAddr, posAddr, oAddr, ps.length, i, t.1, t.2.1, t.2.2],
      i ≤ ps.length, 46 * (ps.length - i) + 2,
      [Assn.list pAddr ps, Assn.list kAddr ks, Assn.list posAddr (bposList ps ks K i),
        Assn.list oAddr (bscatter ps ks out0 i)]⟩)
    with ⟨x0, k0, p0⟩
  · have hx_mem : ps[i]'hhi ∈ ps := List.getElem_mem hhi
    have ⟨hx_lt, hk_lt⟩ := hkeys _ hx_mem
    rw [List.getD_eq_getElem _ _ hx_lt] at hk_lt
    have hkx_eq : ks[ps[i]'hhi]'hx_lt = ks.getD (ps.getD i 0) 0 := by
      rw [List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ hx_lt]
    have hplen : (bposList ps ks K i).length = K + 1 := length_bposList ps ks K i
    have hpos_val : (bposList ps ks K i)[ks[ps[i]'hhi]'hx_lt]'(by wr_omega) =
        bstart ps ks (ks.getD (ps.getD i 0) 0) + bcnt ps ks i (ks.getD (ps.getD i 0) 0) := by
      simp only [bposList, List.getElem_map, List.getElem_range, hkx_eq]
    have hpos_lt : bstart ps ks (ks.getD (ps.getD i 0) 0) +
        bcnt ps ks i (ks.getD (ps.getD i 0) 0) < ps.length := by
      wr_set kx := ks.getD (ps.getD i 0) 0
      have hkx_lt : kx < K := by rw [← hkx_eq]; exact hk_lt
      have h1 : bcnt ps ks i kx < (bucket ps ks kx).length := by
        have hsucc := bcnt_succ (key := ks) hhi kx
        have hself : ks.getD (ps.getD i 0) 0 = kx := rfl
        rw [hself] at hsucc
        simp only [↓reduceIte] at hsucc
        have hle := bcnt_mono ps ks (show i + 1 ≤ ps.length by wr_omega) kx
        rw [bcnt_end] at hle; wr_omega
      have h2 := start_mono (bucket ps ks) (show kx + 1 ≤ K by wr_omega)
      rw [start_succ] at h2
      have h3 := bstart_K hK
      simp only [bstart] at h3 ⊢; wr_omega
    have hslen : (bscatter ps ks out0 i).length = ps.length := by
      rw [length_bscatter, hout]
    sep_run
    · rw [hp_1, ← List.getD_eq_getElem _ 0, hk, hkx_eq]
      exact bposList_set hhi (by rw [← hkx_eq]; exact hk_lt)
    · simp only [bscatter]
      rw [hp_1, ← List.getD_eq_getElem _ 0, hk, List.getD_eq_getElem _ _ (by rw [hplen]; wr_omega),
        hpos_val, List.getD_eq_getElem _ _ hhi]
  · rw [bscatter_end hK hout]
    sep_run

/-! ### Complete stable bucket-grouping procedure -/

wram_def bucketGroup (cntP preP copyP scatP : ℕ) (perm, key, cnt, pos, out, m, K) {
  r := cntP(perm, key, cnt, m)
  r := preP(cnt, K + 1)
  r := copyP(cnt, pos, K + 1)
  r := scatP(perm, key, pos, out, m)
  return 0
}

/-- Stable bucket grouping: given `perm` (length `m`), `key`, zero-initialized `cnt` (length
`K + 1`), scratch `pos` (length `K + 1`), and scratch `out` (length `m`), writes
`boffsets perm key K` to `cnt` and `btargets perm key K` to `out`. -/
def bucketGroupSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (ps, ks, pos0, out0, K) args =>
    ⨆ (pAddr : ℕ) (kAddr : ℕ) (cAddr : ℕ) (posAddr : ℕ) (oAddr : ℕ),
      ⌜args = [pAddr, kAddr, cAddr, posAddr, oAddr, ps.length, K] ∧
        pos0.length = K + 1 ∧ out0.length = ps.length ∧
        (∀ x ∈ ps, x < ks.length ∧ ks.getD x 0 < K) ∧
        ps.length < 2 ^ w ∧ K + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pAddr ps * Assn.list kAddr ks * Assn.list cAddr (List.replicate (K + 1) 0) *
        Assn.list posAddr pos0 * Assn.list oAddr out0
  post := fun (ps, ks, _, _, K) args v =>
    ⨆ (pAddr : ℕ) (kAddr : ℕ) (cAddr : ℕ) (posAddr : ℕ) (oAddr : ℕ),
      ⌜args = [pAddr, kAddr, cAddr, posAddr, oAddr, ps.length, K] ∧ v = 0⌝ *
      Assn.list pAddr ps * Assn.list kAddr ks * Assn.list cAddr (boffsets ps ks K) *
        Assn.list posAddr (bposList ps ks K ps.length) * Assn.list oAddr (btargets ps ks K)

/-- Explicit linear cost of `bucketGroup`. -/
def bucketGroupCost (m K : ℕ) : ℕ := 100 * m + 40 * K + 180

theorem bucketGroup_meets {w : ℕ} {p : Program} {f cntP preP copyP scatP : ℕ}
    (hp : p.procs[f]? = some (bucketGroup cntP preP copyP scatP))
    (hcnt : Meets w p cntP ((bcountSpec w).withCost fun x _ => 45 * x.1.length + 15))
    (hpre : Meets w p preP ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hscat : Meets w p scatP ((bscatterSpec w).withCost fun x _ => 55 * x.1.length + 15)) :
    Meets w p f ((bucketGroupSpec w).withCost fun x _ => bucketGroupCost x.1.length x.2.2.2.2) := by
  sep_enter ⟨ps, ks, pos0, out0, K⟩ with hpos0 hout0 hkeys hmlt hKlt hw
  have hsum : (bcountList ps ks K ps.length).sum = ps.length := by
    have hlast : (prefixSumList (bcountList ps ks K ps.length)).getD K 0 =
        (bcountList ps ks K ps.length).sum := by
      have hlen := length_bcountList ps ks K ps.length
      rw [List.getD_eq_getElem _ _ (by rw [length_prefixSumList, hlen]; wr_omega),
        getElem_prefixSumList (by rw [length_prefixSumList, hlen]; wr_omega),
        ← hlen, List.take_length]
    rw [← hlast, prefixSumList_bcountList, boffsets, offsets_getD _ le_rfl]
    exact bstart_K (fun x hx => (hkeys x hx).2)
  sep_step
  sep_step
  rw [prefixSumList_bcountList]
  sep_step
  sep_step
  sep_run
  simp only [bucketGroupCost, length_bcountList, boffsets, length_offsets]
  push_cast; wr_omega

/-- Module of bucket-grouping procedures (`fillRange`, `bcount`, `bscatterProc`, `bucketGroup`).
`bucketGroup` calls `prefixSums` and `copy` from `arrayMod`. -/
def bucketMod : Module String :=
  ⟨[("fillRange", fun _ => fillRange),
    ("bcount", fun _ => bcount),
    ("bscatterProc", fun _ => bscatterProc),
    ("bucketGroup", fun idx =>
      bucketGroup (idx "bcount") (idx "prefixSums") (idx "copy") (idx "bscatterProc"))]⟩

end MinorDecomp.Planarity
