module

public import WordRAM.Sep.Tactic
public import WordRAM.Std.Array
public import WordRAM.Cost.Dominated
import MinorDecomp.Wram.FastArithHook

/-!
# Insertion sort and LSD radix sort for Section 13 (Korhonen, Lemmas 13.10 and 13.7)

This file provides two reusable deterministic Word-RAM sorting procedures used to group
hyperedges by vertex set (Lemma 13.10) and prechips by boundary (Lemma 13.7):

* `tubrInsSort`: in-place adjacent-swap insertion sort on an array of length `len`, in time
  `O(len^2 + 1)`.
* `tubrCountPass`: one stable counting-sort pass on `m` item IDs stored in `ordIn[0..m-1]`
  keyed by column `col` of a flat `m × kLen` key matrix with entries `< nBkt`, in time
  `O(m + nBkt + 1)`.
* `tubrRadixSort`: `kLen`-pass LSD radix sort producing a permutation `ord` of `List.range m`
  sorted lexicographically by key vector (so equal key vectors form contiguous runs), in time
  `O((kLen + 1) * (m + nBkt + 1))`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure lexicographic order and stable bucket sort -/

/-- Lexicographic `≤` on lists of natural numbers of equal length. -/
def listLexLe : List ℕ → List ℕ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLe as bs)

lemma listLexLe_refl (xs : List ℕ) : listLexLe xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact Or.inr ⟨rfl, ih⟩

lemma listLexLe_antisymm {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (h1 : listLexLe xs ys) (h2 : listLexLe ys xs) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rcases h1 with hlt1 | ⟨rfl, hle1⟩
      · rcases h2 with hlt2 | ⟨rfl, _⟩ <;> wr_omega
      · rcases h2 with hlt2 | ⟨_, hle2⟩
        · wr_omega
        · rw [ih (by simpa using hlen) hle1 hle2]

/-- If `ord` is sorted by `keyVec` under `listLexLe` and `ord[i]` and `ord[j]` (`i ≤ l ≤ j`)
have equal keys, then `ord[l]` has the same key. -/
lemma keyVec_eq_between {keyVec : ℕ → List ℕ} {ord : List ℕ} {kLen : ℕ}
    (hlen : ∀ id ∈ ord, (keyVec id).length = kLen)
    (hsorted : ∀ p q, p < q → q < ord.length →
      listLexLe (keyVec (ord.getD p 0)) (keyVec (ord.getD q 0)))
    {i l j : ℕ} (hil : i ≤ l) (hlj : l ≤ j) (hj : j < ord.length)
    (heq : keyVec (ord.getD i 0) = keyVec (ord.getD j 0)) :
    keyVec (ord.getD l 0) = keyVec (ord.getD i 0) := by
  have h1 : listLexLe (keyVec (ord.getD i 0)) (keyVec (ord.getD l 0)) := by
    rcases eq_or_lt_of_le hil with rfl | hlt
    · exact listLexLe_refl _
    · exact hsorted i l hlt (by wr_omega)
  have h2 : listLexLe (keyVec (ord.getD l 0)) (keyVec (ord.getD j 0)) := by
    rcases eq_or_lt_of_le hlj with rfl | hlt
    · exact listLexLe_refl _
    · exact hsorted l j hlt hj
  rw [← heq] at h2
  have hm_i : ord.getD i 0 ∈ ord := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hm_l : ord.getD l 0 ∈ ord := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  exact listLexLe_antisymm ((hlen _ hm_l).trans (hlen _ hm_i).symm) h2 h1

/-- Key vector of item `id` in a flat row-major table `keys` with row width `kLen`. -/
def keyVecAt (keys : List ℕ) (kLen id : ℕ) : List ℕ :=
  (keys.drop (id * kLen)).take kLen

/-- Suffix of key vector of item `id` starting at column `col`. -/
def keySuffixAt (keys : List ℕ) (kLen col id : ℕ) : List ℕ :=
  (keys.drop (id * kLen + col)).take (kLen - col)

lemma keySuffixAt_zero (keys : List ℕ) (kLen id : ℕ) :
    keySuffixAt keys kLen 0 id = keyVecAt keys kLen id := by
  simp [keySuffixAt, keyVecAt]

lemma keySuffixAt_kLen (keys : List ℕ) (kLen id : ℕ) :
    keySuffixAt keys kLen kLen id = [] := by
  simp [keySuffixAt]

lemma keySuffixAt_cons' {keys : List ℕ} {kLen col id : ℕ}
    (hcol : col < kLen) (hlt : id * kLen + col < keys.length) :
    keySuffixAt keys kLen col id =
      keys.getD (id * kLen + col) 0 :: keySuffixAt keys kLen (col + 1) id := by
  unfold keySuffixAt
  rw [List.drop_eq_getElem_cons hlt]
  have hsub : kLen - col = (kLen - (col + 1)) + 1 := by wr_omega
  rw [hsub, List.take_succ_cons, List.getD_eq_getElem _ _ hlt]
  rfl

/-- Pure stable bucket sort on `ord` by `key : ℕ → ℕ` with buckets `0 .. nBkt - 1`. -/
def stableBucketSort (key : ℕ → ℕ) (nBkt : ℕ) (ord : List ℕ) : List ℕ :=
  (List.range nBkt).flatMap fun b => ord.filter fun id => decide (key id = b)

/-- Number of items in `ord` with `key id < b`. -/
def bktStart (key : ℕ → ℕ) (ord : List ℕ) (b : ℕ) : ℕ :=
  (ord.filter fun id => decide (key id < b)).length

/-- Number of items in `ord` with `key id = b`. -/
def bktCount (key : ℕ → ℕ) (ord : List ℕ) (b : ℕ) : ℕ :=
  (ord.filter fun id => decide (key id = b)).length

lemma bktStart_zero (key : ℕ → ℕ) (ord : List ℕ) : bktStart key ord 0 = 0 := by
  simp [bktStart]

lemma bktStart_succ (key : ℕ → ℕ) (ord : List ℕ) (b : ℕ) :
    bktStart key ord (b + 1) = bktStart key ord b + bktCount key ord b := by
  unfold bktStart bktCount
  induction ord with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases h1 : key x < b
    · have h2 : key x < b + 1 := by wr_omega
      have h3 : key x ≠ b := by wr_omega
      simp only [h1, h2, h3, ↓reduceIte, List.length_cons]; wr_omega
    · by_cases h3 : key x = b
      · have h2 : key x < b + 1 := by wr_omega
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3]
        simp only [List.length_cons]; wr_omega
      · have h2 : ¬ key x < b + 1 := by wr_omega
        simp only [h1, h2, h3, ↓reduceIte]; exact ih

lemma bktStart_eq_len_of_all_lt {key : ℕ → ℕ} {ord : List ℕ} {nBkt : ℕ}
    (hlt : ∀ x ∈ ord, key x < nBkt) : bktStart key ord nBkt = ord.length := by
  unfold bktStart
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hlt x hx))]

lemma bktStart_mono (key : ℕ → ℕ) (ord : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    bktStart key ord a ≤ bktStart key ord b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [bktStart_succ]; wr_omega

lemma stableBucketSort_length_prefix (key : ℕ → ℕ) (ord : List ℕ) (b : ℕ) :
    ((List.range b).flatMap fun c => ord.filter fun id => decide (key id = c)).length =
      bktStart key ord b := by
  induction b with
  | zero => simp [bktStart]
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      bktStart_succ, bktCount]

lemma stableBucketSort_length {key : ℕ → ℕ} {nBkt : ℕ} {ord : List ℕ}
    (hlt : ∀ x ∈ ord, key x < nBkt) :
    (stableBucketSort key nBkt ord).length = ord.length := by
  rw [stableBucketSort, stableBucketSort_length_prefix, bktStart_eq_len_of_all_lt hlt]

lemma stableBucketSort_perm {key : ℕ → ℕ} {nBkt : ℕ} {ord : List ℕ}
    (hlt : ∀ x ∈ ord, key x < nBkt) :
    (stableBucketSort key nBkt ord).Perm ord := by
  -- Show `count x` matches for every `x`.
  rw [List.perm_iff_count]
  intro x
  unfold stableBucketSort
  rw [List.count_flatMap]
  by_cases hx : key x < nBkt
  · have hmem : key x ∈ List.range nBkt := List.mem_range.mpr hx
    have hsum : ((List.range nBkt).map fun b =>
        (ord.filter fun id => decide (key id = b)).count x).sum =
        (ord.filter fun id => decide (key id = key x)).count x := by
      have hsub : ∀ b ∈ List.range nBkt, b ≠ key x →
          (ord.filter fun id => decide (key id = b)).count x = 0 := by
        intro b _ hne
        rw [List.count_eq_zero]
        intro hmx
        have := (List.mem_filter.mp hmx).2
        simp [Ne.symm hne] at this
      have hnd : (List.range nBkt).Nodup := List.nodup_range
      clear hx
      generalize List.range nBkt = L at hmem hsub hnd ⊢
      induction L with
      | nil => simp at hmem
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hml
        · have h0 : ∀ b ∈ l, (ord.filter fun id => decide (key id = b)).count x = 0 :=
            fun b hb => hsub b (List.mem_cons_of_mem _ hb) (fun heq => hnd.1 (heq ▸ hb))
          have hsum0 : (l.map fun b => (ord.filter fun id => decide (key id = b)).count x).sum = 0 := by
            rw [List.sum_eq_zero_iff]; intro v hv
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv; exact h0 b hb
          wr_omega
        · have ha : a ≠ key x := fun heq => hnd.1 (heq ▸ hml)
          rw [hsub a (List.mem_cons_self ..) ha, Nat.zero_add]
          exact ih hml (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) hnd.2
    dsimp only [Function.comp_def]
    rw [hsum, List.count_filter]
    simp
  · have h0 : ord.count x = 0 := by
      rw [List.count_eq_zero]; intro hmx; exact hx (hlt x hmx)
    rw [h0, List.sum_eq_zero_iff]
    intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    dsimp only [Function.comp_def]
    rw [List.count_eq_zero]; intro hmx
    have h1 := List.mem_filter.mp hmx
    exact hx (hlt x h1.1)

/-- Element lookup in `stableBucketSort` by bucket `b` and offset `r` within bucket `b`. -/
lemma stableBucketSort_getElem {key : ℕ → ℕ} {nBkt : ℕ} {ord : List ℕ}
    {b r : ℕ} (hb : b < nBkt) (hr : r < bktCount key ord b)
    (hlt : bktStart key ord b + r < (stableBucketSort key nBkt ord).length) :
    (stableBucketSort key nBkt ord)[bktStart key ord b + r]'hlt =
      (ord.filter fun id => decide (key id = b))[r]'hr := by
  have hsplit : List.range nBkt = List.range b ++ [b] ++ (List.range (nBkt - (b + 1))).map (· + (b + 1)) := by
    apply List.ext_getElem
    · simp; wr_omega
    · intro i h1 h2
      by_cases hi1 : i < b
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
        simp
      · by_cases hi2 : i = b
        · subst hi2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; wr_omega)]
          simp; wr_omega
  have hflat : stableBucketSort key nBkt ord =
      ((List.range b).flatMap fun c => ord.filter fun id => decide (key id = c)) ++
      (ord.filter fun id => decide (key id = b)) ++
      (((List.range (nBkt - (b + 1))).map (· + (b + 1))).flatMap fun c =>
        ord.filter fun id => decide (key id = c)) := by
    unfold stableBucketSort
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hlen1 := stableBucketSort_length_prefix key ord b
  have hlen2 : (ord.filter fun id => decide (key id = b)).length = bktCount key ord b := rfl
  simp only [hflat]
  rw [List.getElem_append_left (by rw [List.length_append, hlen1, hlen2]; wr_omega)]
  rw [List.getElem_append_right (by rw [hlen1]; wr_omega)]
  congr 1; wr_omega

/-- Every index `idx < (stableBucketSort key nBkt ord).length` decomposes uniquely into
`bktStart key ord b + r` with `b < nBkt` and `r < bktCount key ord b`. -/
lemma exists_bucket_offset {key : ℕ → ℕ} {nBkt : ℕ} {ord : List ℕ}
    (hlt_all : ∀ x ∈ ord, key x < nBkt) {idx : ℕ} (hidx : idx < ord.length) :
    ∃ b r, b < nBkt ∧ r < bktCount key ord b ∧ idx = bktStart key ord b + r := by
  have htot : bktStart key ord nBkt = ord.length := bktStart_eq_len_of_all_lt hlt_all
  have hrec : ∀ m ≤ nBkt, idx < bktStart key ord m →
      ∃ b r, b < m ∧ r < bktCount key ord b ∧ idx = bktStart key ord b + r := by
    intro m
    induction m with
    | zero => intro _ h; rw [bktStart_zero] at h; wr_omega
    | succ m ih =>
      intro hm hlt
      rw [bktStart_succ] at hlt
      by_cases hlt' : idx < bktStart key ord m
      · obtain ⟨b, r, hb, hr, heq⟩ := ih (by wr_omega) hlt'
        exact ⟨b, r, by wr_omega, hr, heq⟩
      · exact ⟨m, idx - bktStart key ord m, Nat.lt_succ_self m, by wr_omega, by wr_omega⟩
  exact hrec nBkt le_rfl (htot.symm ▸ hidx)

/-- Stability + monotonicity of `stableBucketSort`: if `ord` is sorted by `f` (under `listLexLe`),
then `stableBucketSort key nBkt ord` is sorted by `fun id => key id :: f id`. -/
lemma stableBucketSort_sorted {key : ℕ → ℕ} {f : ℕ → List ℕ} {nBkt : ℕ} {ord : List ℕ}
    (hlt_all : ∀ x ∈ ord, key x < nBkt)
    (hord : ∀ p q, p < q → q < ord.length →
      listLexLe (f (ord.getD p 0)) (f (ord.getD q 0))) :
    ∀ p q, p < q → q < (stableBucketSort key nBkt ord).length →
      listLexLe
        (key ((stableBucketSort key nBkt ord).getD p 0) :: f ((stableBucketSort key nBkt ord).getD p 0))
        (key ((stableBucketSort key nBkt ord).getD q 0) :: f ((stableBucketSort key nBkt ord).getD q 0)) := by
  intro p q hpq hq
  have hlen := stableBucketSort_length hlt_all
  obtain ⟨bp, rp, hbp, hrp, hp_eq⟩ := exists_bucket_offset hlt_all (by wr_omega : p < ord.length)
  obtain ⟨bq, rq, hbq, hrq, hq_eq⟩ := exists_bucket_offset hlt_all (by wr_omega : q < ord.length)
  have hgp : (stableBucketSort key nBkt ord).getD p 0 =
      (ord.filter fun id => decide (key id = bp))[rp]'hrp := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have hp' : bktStart key ord bp + rp < (stableBucketSort key nBkt ord).length := by wr_omega
    have h1 := stableBucketSort_getElem hbp hrp hp'
    convert h1 using 2
  have hgq : (stableBucketSort key nBkt ord).getD q 0 =
      (ord.filter fun id => decide (key id = bq))[rq]'hrq := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have hq' : bktStart key ord bq + rq < (stableBucketSort key nBkt ord).length := by wr_omega
    have h1 := stableBucketSort_getElem hbq hrq hq'
    convert h1 using 2
  have hkp : key ((stableBucketSort key nBkt ord).getD p 0) = bp := by
    rw [hgp]; simpa using (List.mem_filter.mp (List.getElem_mem hrp)).2
  have hkq : key ((stableBucketSort key nBkt ord).getD q 0) = bq := by
    rw [hgq]; simpa using (List.mem_filter.mp (List.getElem_mem hrq)).2
  rw [hkp, hkq]
  by_cases hlt_b : bp < bq
  · exact Or.inl hlt_b
  · have hbe : bp = bq := by
      by_contra hne
      have hgt : bq + 1 ≤ bp := by wr_omega
      have hmono := bktStart_mono key ord hgt
      rw [bktStart_succ] at hmono
      wr_omega
    subst hbe
    have hrpq : rp < rq := by wr_omega
    -- Sublist preserves order!
    have hsub : (ord.filter fun id => decide (key id = bp)).Sublist ord := List.filter_sublist
    -- Extract strictly increasing indices in `ord` for `rp < rq` in a sublist.
    have hsub_idx : ∀ {L₁ L₂ : List ℕ}, L₁.Sublist L₂ →
        ∀ (i j : ℕ) (hi : i < L₁.length) (hj : j < L₁.length), i < j →
          ∃ (i' j' : ℕ) (hi' : i' < L₂.length) (hj' : j' < L₂.length),
            i' < j' ∧ L₂[i']'hi' = L₁[i]'hi ∧ L₂[j']'hj' = L₁[j]'hj := by
      intro L₁ L₂ hs
      induction hs with
      | slnil => intro i _ hi; simp at hi
      | cons a _ ih =>
        intro i j hi hj hij
        obtain ⟨i', j', hi', hj', hlt', h1, h2⟩ := ih i j hi hj hij
        exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj', Nat.succ_lt_succ hlt', h1, h2⟩
      | cons_cons a hrest ih =>
        intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => wr_omega
          | succ j =>
            have hmem := List.getElem_mem (by simpa using hj : j < _)
            obtain ⟨j', hj', hj'eq⟩ := List.mem_iff_getElem.mp (List.Sublist.subset hrest hmem)
            exact ⟨0, j' + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj', Nat.zero_lt_succ _, rfl, hj'eq⟩
        | succ i =>
          cases j with
          | zero => wr_omega
          | succ j =>
            obtain ⟨i', j', hi', hj', hlt', h1, h2⟩ :=
              ih i j (by simpa using hi) (by simpa using hj) (by wr_omega)
            exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj', Nat.succ_lt_succ hlt', h1, h2⟩
    obtain ⟨ip, iq, hip, hiq, hlt', hep, heq⟩ := hsub_idx hsub rp rq hrp hrq hrpq
    refine Or.inr ⟨rfl, ?_⟩
    rw [hgp, hgq, ← hep, ← heq, ← List.getD_eq_getElem _ 0 hip, ← List.getD_eq_getElem _ 0 hiq]
    exact hord ip iq hlt' hiq

/-! ## Procedure 1: In-place adjacent-swap insertion sort (`tubrInsSort`) -/

/-- In-place insertion sort (ascending) on `aP[0 .. len - 1]`. -/
wram_def tubrInsSort (aP, len) {
  i := 0
  while i < len {
    j := i
    done := 0
    while done == 0 {
      if 0 < j {
        a := mem[aP + (j - 1)]
        b := mem[aP + j]
        if b < a {
          mem[aP + (j - 1)] := b
          mem[aP + j] := a
          j := j - 1
        } else {
          done := 1
        }
      } else {
        done := 1
      }
    }
    i := i + 1
  }
  return 0
}

/-- Outer loop invariant for `tubrInsSort`. -/
def InsOuterInv (xs cur : List ℕ) (i : ℕ) : Prop :=
  i ≤ xs.length ∧ cur.length = xs.length ∧ cur.Perm xs ∧
  ∀ r s, r < s → s < i → cur.getD r 0 ≤ cur.getD s 0

/-- Partial sortedness invariant for the inner loop of `tubrInsSort`:
the prefix `cur[0 .. i]` is sorted everywhere except possibly at the boundary `(j - 1, j)`. -/
def InsInnerInv (xs cur : List ℕ) (i j done : ℕ) : Prop :=
  cur.length = xs.length ∧ cur.Perm xs ∧ j ≤ i ∧ i < xs.length ∧ (done = 0 ∨ done = 1) ∧
  (∀ p q, p < q → q ≤ i → q ≠ j → cur.getD p 0 ≤ cur.getD q 0) ∧
  (∀ q, j < q → q ≤ i → cur.getD j 0 ≤ cur.getD q 0) ∧
  (done ≠ 0 → ∀ p q, p < q → q ≤ i → cur.getD p 0 ≤ cur.getD q 0)

private lemma list_swap_perm {cur : List ℕ} {i j : ℕ} (hi : i < cur.length) (hj : j < cur.length)
    (hne : i ≠ j) :
    ((cur.set i (cur[j]'hj)).set j (cur[i]'hi)).Perm cur := by
  have hlen : ((cur.set i (cur[j]'hj)).set j (cur[i]'hi)).length = cur.length := by simp
  rw [List.perm_iff_count]
  intro x
  -- Express `count x L` via `Finset.card` on `Fin L.length`.
  have hcnt : ∀ (L : List ℕ), L.count x =
      ((Finset.univ : Finset (Fin L.length)).filter fun p => L[p.1] = x).card := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.count_cons, ih]
      have hcard := Fin.card_filter_univ_succ (fun p : Fin (l.length + 1) => (a :: l)[p.1] = x)
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at hcard
      by_cases h : a = x
      · subst h; simp [hcard, Nat.add_comm]
      · simp [h, hcard]
  rw [hcnt, hcnt]
  let L' := (cur.set i (cur[j]'hj)).set j (cur[i]'hi)
  refine Finset.card_bij (fun (p : Fin L'.length) _ =>
    if p.1 = i then ⟨j, hj⟩ else if p.1 = j then ⟨i, hi⟩ else ⟨p.1, hlen ▸ p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    split_ifs with h1 h2
    · simp only [h1, List.getElem_set, Ne.symm hne, ↓reduceIte] at hp; exact hp
    · simp only [h2, List.getElem_set, ↓reduceIte] at hp; exact hp
    · simp only [List.getElem_set, Ne.symm h1, Ne.symm h2, ↓reduceIte] at hp; exact hp
  · intro p1 _ p2 _ heq
    apply Fin.ext
    split_ifs at heq with h1 h2 h3 h4 h5 h6
    · wr_omega
    · have := congrArg Fin.val heq; dsimp at this; wr_omega
    · have := congrArg Fin.val heq; dsimp at this; wr_omega
    · have := congrArg Fin.val heq; dsimp at this; wr_omega
    · wr_omega
    · have := congrArg Fin.val heq; dsimp at this; wr_omega
    · have := congrArg Fin.val heq; dsimp at this; wr_omega
    · have := congrArg Fin.val heq; dsimp at this; wr_omega
    · simpa using congrArg Fin.val heq
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases h1 : q.1 = i
    · refine ⟨⟨j, by wr_omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_set]
        simpa [h1] using hq
      · apply Fin.ext; simp [Ne.symm hne, h1]
    · by_cases h2 : q.1 = j
      · refine ⟨⟨i, by wr_omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_set]
          simpa [Ne.symm hne, h2] using hq
        · apply Fin.ext; simp [h2]
      · refine ⟨⟨q.1, by wr_omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_set]
          simp [Ne.symm h1, Ne.symm h2, hq]
        · apply Fin.ext; simp [h1, h2]

private lemma insInnerInv_swap {xs cur : List ℕ} {i j : ℕ}
    (hinv : InsInnerInv xs cur i j 0) (hj0 : 0 < j)
    (hba : cur[j]'(by have := hinv.1; have := hinv.2.2.1; have := hinv.2.2.2.1; wr_omega) <
           cur[j - 1]'(by have := hinv.1; have := hinv.2.2.1; have := hinv.2.2.2.1; wr_omega)) :
    let hjm1 : j - 1 < cur.length := by have := hinv.1; have := hinv.2.2.1; have := hinv.2.2.2.1; wr_omega
    let hj : j < cur.length := by have := hinv.1; have := hinv.2.2.1; have := hinv.2.2.2.1; wr_omega
    InsInnerInv xs ((cur.set (j - 1) (cur[j]'hj)).set j (cur[j - 1]'hjm1)) i (j - 1) 0 := by
  obtain ⟨hlen, hperm, hji, hi, _, h1, h2, _⟩ := hinv
  have hjm1 : j - 1 < cur.length := by wr_omega
  have hj : j < cur.length := by wr_omega
  wr_set cur' := (cur.set (j - 1) (cur[j]'hj)).set j (cur[j - 1]'hjm1)
  have hlen' : cur'.length = cur.length := by simp [cur']
  have hget : ∀ k, k < cur.length →
      cur'.getD k 0 = if k = j then cur.getD (j - 1) 0
                      else if k = j - 1 then cur.getD j 0
                      else cur.getD k 0 := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    dsimp only [cur']
    by_cases hkj : k = j
    · subst hkj; rw [List.getElem_set_self, List.getD_eq_getElem _ _ hjm1]; simp
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hk1 : k = j - 1
      · subst hk1; rw [List.getElem_set_self, List.getD_eq_getElem _ _ hj]; simp [hkj]
      · rw [List.getElem_set_ne (Ne.symm hk1), List.getD_eq_getElem _ _ hk]; simp [hkj, hk1]
  have hba' : cur.getD j 0 < cur.getD (j - 1) 0 := by
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjm1]; exact hba
  refine ⟨by simp [hlen], (list_swap_perm hjm1 hj (by wr_omega)).trans hperm,
    by wr_omega, hi, Or.inl rfl, ?_, ?_, fun h => (h rfl).elim⟩
  · intro p q hpq hqi hqne
    rw [hget p (by wr_omega), hget q (by wr_omega)]
    by_cases hqj : q = j
    · rw [hqj, ite_eq_left rfl, ite_eq_right (by wr_omega : p ≠ j)]
      by_cases hp1 : p = j - 1
      · rw [ite_eq_left hp1]; wr_omega
      · rw [ite_eq_right hp1]
        exact h1 p (j - 1) (by wr_omega) (by wr_omega) (by wr_omega)
    · rw [ite_eq_right hqj, ite_eq_right hqne]
      by_cases hpj : p = j
      · rw [ite_eq_left hpj]
        exact h1 (j - 1) q (by wr_omega) hqi hqj
      · rw [ite_eq_right hpj]
        by_cases hp1 : p = j - 1
        · rw [ite_eq_left hp1]
          exact h2 q (by wr_omega) hqi
        · rw [ite_eq_right hp1]
          exact h1 p q hpq hqi hqj
  · intro q hqj1 hqi
    rw [hget (j - 1) (by wr_omega), hget q (by wr_omega)]
    rw [ite_eq_right (by wr_omega : j - 1 ≠ j), ite_eq_left rfl]
    by_cases hqj : q = j
    · rw [ite_eq_left hqj]; wr_omega
    · rw [ite_eq_right hqj, ite_eq_right (by wr_omega : q ≠ j - 1)]
      exact h2 q (by wr_omega) hqi

/-- Specification of `tubrInsSort`. -/
def tubrInsSortSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args => ⨆ aP : ℕ,
    ⌜args = [aP, xs.length] ∧ aP + xs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list aP xs
  post := fun xs args r => ⨆ (aP : ℕ) (ys : List ℕ),
    ⌜args = [aP, xs.length] ∧ r = 0 ∧ ys.length = xs.length ∧ ys.Perm xs ∧
      ∀ p q, p < q → q < ys.length → ys.getD p 0 ≤ ys.getD q 0⌝ *
    Assn.list aP ys

set_option maxHeartbeats 600000 in
theorem tubrInsSort_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tubrInsSort) :
    Meets w p f ((tubrInsSortSpec w).withCost fun xs _ => 60 * xs.length * xs.length + 70 * xs.length + 40) := by
  sep_enter xs with haP h1W
  sep_step -- i := 0
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[aP, xs.length, q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      InsOuterInv xs q.2.1 q.1,
      (60 * xs.length + 70) * (xs.length - q.1) + 20,
      [Assn.list aP q.2.1]⟩ : SInv))
    (fun q => xs.length - q.1)
    from (0, xs, 0, 0, 0, 0)
    with ⟨qi, qcur, qj, qdone, qa, qb⟩
  · sep_step -- j := i
    sep_step -- done := 0
    have hi_lt : qi < xs.length := hcond
    sep_while (fun (r : ℕ × ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[aP, xs.length, qi, r.1, r.2.1, r.2.2.2.1, r.2.2.2.2],
        InsInnerInv xs r.2.2.1 qi r.1 r.2.1,
        50 * (1 - r.2.1) * (r.1 + 1) + (60 * xs.length + 70) * (xs.length - (qi + 1)) + 30,
        [Assn.list aP r.2.2.1]⟩ : SInv))
      (fun r => (1 - r.2.1) * (r.1 + 1))
      from (qi, 0, qcur, qa, qb)
      with ⟨rj, rdone, rcur, ra, rb⟩
    · have hrd0 : rdone = 0 := hcond_1
      subst hrd0
      have hlen_r : rcur.length = xs.length := hinv_1.1
      have haP' : aP + rcur.length < 2 ^ w := by wr_omega
      have hrj_le : rj ≤ qi := hinv_1.2.2.1
      sep_step
      · -- `0 < rj`
        have hj0 : 0 < rj := hcond_2
        have hjm1 : rj - 1 < rcur.length := by wr_omega
        have hj : rj < rcur.length := by wr_omega
        sep_step -- a := mem[aP + (j - 1)]
        try subst a
        sep_step -- b := mem[aP + j]
        sep_step
        · -- `b < a`
          have hswap := insInnerInv_swap hinv_1 hj0 hcond_3
          sep_step -- mem[aP + (j - 1)] := b
          sep_step -- mem[aP + j] := a
          sep_step -- j := j - 1
        · -- `¬ (b < a)` → `done := 1`
          have hle_ab : rcur.getD (rj - 1) 0 ≤ rcur.getD rj 0 := by
            rw [List.getD_eq_getElem _ _ hjm1, List.getD_eq_getElem _ _ hj]; wr_omega
          sep_step -- done := 1
          refine ⟨hinv_1.1, hinv_1.2.1, hinv_1.2.2.1, hinv_1.2.2.2.1, Or.inr rfl,
            hinv_1.2.2.2.2.2.1, hinv_1.2.2.2.2.2.2.1, fun _ r s hrs hsi => ?_⟩
          by_cases hsj : s = rj
          · rw [hsj]
            by_cases hr1 : r = rj - 1
            · rw [hr1]; exact hle_ab
            · exact le_trans (hinv_1.2.2.2.2.2.1 r (rj - 1) (by wr_omega) (by wr_omega) (by wr_omega)) hle_ab
          · exact hinv_1.2.2.2.2.2.1 r s hrs hsi hsj
      · -- `rj = 0` → `done := 1`
        have hj0 : rj = 0 := by wr_omega
        subst hj0
        sep_step -- done := 1
        refine ⟨hinv_1.1, hinv_1.2.1, hinv_1.2.2.1, hinv_1.2.2.2.1, Or.inr rfl,
          hinv_1.2.2.2.2.2.1, hinv_1.2.2.2.2.2.2.1, fun _ r s hrs hsi => ?_⟩
        exact hinv_1.2.2.2.2.2.1 r s hrs hsi (by wr_omega)
    · -- Inner loop exit (`rdone ≠ 0`)
      have hrd1 : rdone = 1 := by rcases hinv_1.2.2.2.2.1 with h | h <;> wr_omega
      subst hrd1
      have hsorted' := hinv_1.2.2.2.2.2.2.2 hcond_1
      sep_step -- i := i + 1
      exact ⟨by wr_omega, hinv_1.1, hinv_1.2.1, fun r s hrs hsi => hsorted' r s hrs (by wr_omega)⟩
    · -- Initial inner invariant
      refine ⟨hinv.2.1, hinv.2.2.1, le_rfl, hi_lt, Or.inl rfl,
        fun r s hrs hsi hne => hinv.2.2.2 r s hrs (by wr_omega),
        fun s hs hsi => by wr_omega, fun h => (h rfl).elim⟩
  · -- Outer loop exit (`qi = xs.length`)
    have hqi_eq : qi = xs.length := by have := hinv.1; wr_omega
    sep_run
    · exact hinv.2.1
    · exact hinv.2.2.1
    · intro r s hrs hs
      have := hinv.2.1
      exact hinv.2.2.2 r s hrs (by wr_omega)

/-! ## Procedure 2: Stable counting-sort pass (`tubrCountPass`) -/

/-- One stable counting-sort pass on `m` items (`ordIn[0..m-1]`) keyed by column `col` of
a flat `m × kLen` key matrix with entries `< nBkt`. -/
wram_def tubrCountPass (keysP, ordInP, ordOutP, cntP, m, kLen, col, nBkt) {
  for b in 0 .. nBkt {
    mem[cntP + b] := 0
  }
  i := 0
  while i < m {
    id := mem[ordInP + i]
    v := mem[keysP + (id * kLen + col)]
    mem[cntP + v] := mem[cntP + v] + 1
    i := i + 1
  }
  acc := 0
  b := 0
  while b < nBkt {
    c := mem[cntP + b]
    mem[cntP + b] := acc
    acc := acc + c
    b := b + 1
  }
  i := 0
  while i < m {
    id := mem[ordInP + i]
    v := mem[keysP + (id * kLen + col)]
    pos := mem[cntP + v]
    mem[ordOutP + pos] := id
    mem[cntP + v] := pos + 1
    i := i + 1
  }
  return 0
}

/-- Input bundle for `tubrCountPassSpec`. -/
structure CountPassIn where
  keys : List ℕ
  ordIn : List ℕ
  ordOut : List ℕ
  cnt : List ℕ
  m : ℕ
  kLen : ℕ
  col : ℕ
  nBkt : ℕ

/-- Specification of `tubrCountPass`. -/
def tubrCountPassSpec (w : ℕ) : Spec CountPassIn where
  pre := fun I args => ⨆ (keysP : ℕ) (ordInP : ℕ) (ordOutP : ℕ) (cntP : ℕ),
    ⌜args = [keysP, ordInP, ordOutP, cntP, I.m, I.kLen, I.col, I.nBkt] ∧
      I.keys.length = I.m * I.kLen ∧ I.ordIn.length = I.m ∧ I.ordOut.length = I.m ∧
      I.cnt.length = I.nBkt ∧ I.col < I.kLen ∧
      (∀ id ∈ I.ordIn, id < I.m) ∧
      (∀ id ∈ I.ordIn, I.keys.getD (id * I.kLen + I.col) 0 < I.nBkt) ∧
      keysP + I.keys.length < 2 ^ w ∧ ordInP + I.m < 2 ^ w ∧
      ordOutP + I.m < 2 ^ w ∧ cntP + I.nBkt < 2 ^ w ∧
      I.m < 2 ^ w ∧ I.nBkt < 2 ^ w ∧ I.m * I.kLen < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list keysP I.keys * Assn.list ordInP I.ordIn *
    Assn.list ordOutP I.ordOut * Assn.list cntP I.cnt
  post := fun I args r => ⨆ (keysP : ℕ) (ordInP : ℕ) (ordOutP : ℕ) (cntP : ℕ) (cnt' : List ℕ),
    ⌜args = [keysP, ordInP, ordOutP, cntP, I.m, I.kLen, I.col, I.nBkt] ∧
      r = 0 ∧ cnt'.length = I.nBkt⌝ *
    Assn.list keysP I.keys * Assn.list ordInP I.ordIn *
    Assn.list ordOutP (stableBucketSort (fun id => I.keys.getD (id * I.kLen + I.col) 0) I.nBkt I.ordIn) *
    Assn.list cntP cnt'

private lemma bktCount_take_succ (key : ℕ → ℕ) {ord : List ℕ} {i b : ℕ} (hi : i < ord.length) :
    bktCount key (ord.take (i + 1)) b =
      bktCount key (ord.take i) b + if key (ord[i]'hi) = b then 1 else 0 := by
  unfold bktCount
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append,
    List.length_append]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> simp

private lemma filter_take_succ (key : ℕ → ℕ) {ord : List ℕ} {i b : ℕ} (hi : i < ord.length) :
    (ord.take (i + 1)).filter (fun id => decide (key id = b)) =
      (ord.take i).filter (fun id => decide (key id = b)) ++
        if key (ord[i]'hi) = b then [ord[i]'hi] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

private lemma bktCount_take_le (key : ℕ → ℕ) (ord : List ℕ) (i b : ℕ) :
    bktCount key (ord.take i) b ≤ bktCount key ord b := by
  unfold bktCount
  exact ((List.take_sublist i ord).filter _).length_le

private lemma bktStart_add_bktCount_le {key : ℕ → ℕ} {ord : List ℕ} {nBkt b : ℕ}
    (hlt : ∀ x ∈ ord, key x < nBkt) (hb : b < nBkt) :
    bktStart key ord b + bktCount key ord b ≤ ord.length := by
  rw [← bktStart_succ]
  exact le_trans (bktStart_mono key ord hb) (le_of_eq (bktStart_eq_len_of_all_lt hlt))

/-- Loop 2 invariant for `tubrCountPass`. -/
def CountL2Inv (I : CountPassIn) (key : ℕ → ℕ) (i : ℕ) (cnt : List ℕ) : Prop :=
  i ≤ I.m ∧ cnt.length = I.nBkt ∧ ∀ b < I.nBkt, cnt.getD b 0 = bktCount key (I.ordIn.take i) b

/-- Loop 3 invariant for `tubrCountPass`. -/
def CountL3Inv (I : CountPassIn) (key : ℕ → ℕ) (qb acc : ℕ) (cnt : List ℕ) : Prop :=
  qb ≤ I.nBkt ∧ acc = bktStart key I.ordIn qb ∧ cnt.length = I.nBkt ∧
  (∀ b < qb, cnt.getD b 0 = bktStart key I.ordIn b) ∧
  (∀ b, qb ≤ b → b < I.nBkt → cnt.getD b 0 = bktCount key I.ordIn b)

/-- Loop 4 invariant for `tubrCountPass`. -/
def CountL4Inv (I : CountPassIn) (key : ℕ → ℕ) (si : ℕ) (sout scnt : List ℕ) : Prop :=
  si ≤ I.m ∧ sout.length = I.m ∧ scnt.length = I.nBkt ∧
  (∀ b < I.nBkt, scnt.getD b 0 = bktStart key I.ordIn b + bktCount key (I.ordIn.take si) b) ∧
  (∀ b < I.nBkt, ∀ r (hr : r < bktCount key (I.ordIn.take si) b),
    sout.getD (bktStart key I.ordIn b + r) 0 =
      ((I.ordIn.take si).filter fun id => decide (key id = b))[r]'hr)

set_option maxHeartbeats 800000 in
theorem tubrCountPass_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrCountPass) :
    Meets w p f ((tubrCountPassSpec w).withCost fun I _ => 110 * I.m + 80 * I.nBkt + 160) := by
  sep_enter I with hkeysL hordInL hordOutL hcntL hcol hIdLt hKeyLt
    hkeysP hordInP hordOutP hcntP hmW hnW hmkW h1W
  wr_set key : ℕ → ℕ := fun id => I.keys.getD (id * I.kLen + I.col) 0
  have hordInP' : ordInP + I.ordIn.length < 2 ^ w := by rw [hordInL]; exact hordInP
  have hordOutP' : ordOutP + I.ordOut.length < 2 ^ w := by rw [hordOutL]; exact hordOutP
  have hcntP' : cntP + I.cnt.length < 2 ^ w := by rw [hcntL]; exact hcntP
  -- Loop 1: zero `cnt[0..nBkt-1]`.
  -- Registers: [keysP, ordInP, ordOutP, cntP, m, kLen, col, nBkt, b, i, id, v, acc, c, pos]
  sep_for fun b =>
    ⟨[keysP, ordInP, ordOutP, cntP, I.m, I.kLen, I.col, I.nBkt, b, 0, 0, 0, 0, 0, 0],
     b ≤ I.nBkt,
     110 * I.m + 55 * I.nBkt + 10 * (I.nBkt - b) + 120,
     [Assn.list keysP I.keys, Assn.list ordInP I.ordIn, Assn.list ordOutP I.ordOut,
      Assn.list cntP ((List.replicate I.nBkt 0).take b ++ I.cnt.drop b)]⟩
  · -- Loop 1 body
    sep_run
    exact set_take_append_drop (by simpa [hcntL] using hhi) (by simp [hcntL]) (by simp)
  · -- After Loop 1: `cnt = List.replicate nBkt 0`
    have hcnt0 : (List.replicate I.nBkt 0).take I.nBkt ++ I.cnt.drop I.nBkt = List.replicate I.nBkt 0 := by
      rw [List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    rw [hcnt0]
    sep_step -- i := 0
    -- Loop 2: histogram into `cnt`.
    sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[keysP, ordInP, ordOutP, cntP, I.m, I.kLen, I.col, I.nBkt, I.nBkt, q.1, q.2.2.1, q.2.2.2, 0, 0, 0],
        CountL2Inv I key q.1 q.2.1,
        110 * I.m - 45 * q.1 + 50 * I.nBkt + 100,
        [Assn.list keysP I.keys, Assn.list ordInP I.ordIn, Assn.list ordOutP I.ordOut,
         Assn.list cntP q.2.1]⟩ : SInv))
      (fun q => I.m - q.1)
      from (0, List.replicate I.nBkt 0, 0, 0)
      with ⟨qi, qcnt, qid, qv⟩
    · -- Loop 2 body (`qi < I.m`)
      have hi_lt : qi < I.ordIn.length := by rw [hordInL]; exact hcond
      have hid_mem : I.ordIn[qi]'hi_lt ∈ I.ordIn := List.getElem_mem hi_lt
      have hid_lt : I.ordIn[qi]'hi_lt < I.m := hIdLt _ hid_mem
      have hidx_lt : I.ordIn[qi]'hi_lt * I.kLen + I.col < I.keys.length := by
        rw [hkeysL]
        have : (I.ordIn[qi]'hi_lt + 1) * I.kLen ≤ I.m * I.kLen :=
          Nat.mul_le_mul_right I.kLen hid_lt
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have hv_eq : I.keys[I.ordIn[qi]'hi_lt * I.kLen + I.col]'hidx_lt = key (I.ordIn[qi]'hi_lt) :=
        (List.getD_eq_getElem I.keys 0 hidx_lt).symm
      have hv_lt : key (I.ordIn[qi]'hi_lt) < I.nBkt := hKeyLt _ hid_mem
      have hv_cnt : key (I.ordIn[qi]'hi_lt) < qcnt.length := by rw [hinv_1.2.1]; exact hv_lt
      have hqcntP : cntP + qcnt.length < 2 ^ w := by rw [hinv_1.2.1]; exact hcntP
      have hmulW : I.ordIn[qi]'hi_lt * I.kLen < 2 ^ w :=
        lt_of_le_of_lt (Nat.mul_le_mul_right I.kLen (le_of_lt hid_lt)) hmkW
      have hval_le : qcnt[key (I.ordIn[qi]'hi_lt)]'hv_cnt + 1 ≤ I.m := by
        rw [← List.getD_eq_getElem _ _ hv_cnt, hinv_1.2.2 _ hv_lt]
        have hle := bktCount_take_le key I.ordIn (qi + 1) (key (I.ordIn[qi]'hi_lt))
        rw [bktCount_take_succ key hi_lt, ite_eq_left rfl] at hle
        have hle2 : bktCount key I.ordIn (key (I.ordIn[qi]'hi_lt)) ≤ I.ordIn.length :=
          List.length_filter_le _ _
        wr_omega
      sep_step -- id := mem[ordInP + i]
      try subst id
      sep_step -- v := mem[keysP + (id * kLen + col)]
      rw [hv_eq] at *
      try subst v
      sep_step -- mem[cntP + v] := mem[cntP + v] + 1
      sep_step -- i := i + 1
      refine ⟨by wr_omega, by simp [hinv_1.2.1], fun b hb => ?_⟩
      rw [bktCount_take_succ key hi_lt]
      by_cases hbe : b = key (I.ordIn[qi]'hi_lt)
      · subst hbe
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_set_self, ite_eq_left rfl,
          ← List.getD_eq_getElem _ _ hv_cnt, hinv_1.2.2 _ hv_lt]
      · rw [List.getD_eq_getElem _ _ (by simp [hinv_1.2.1]; exact hb),
          List.getElem_set_ne (Ne.symm hbe), ← List.getD_eq_getElem _ _ (by rw [hinv_1.2.1]; exact hb),
          hinv_1.2.2 b hb, ite_eq_right (Ne.symm hbe), Nat.add_zero]
    · -- After Loop 2: `qi = I.m`, `qcnt[b] = bktCount key I.ordIn b`
      have hqi_eq : qi = I.m := by have := hinv_1.1; wr_omega
      have hcnt_hist : ∀ b < I.nBkt, qcnt.getD b 0 = bktCount key I.ordIn b := by
        intro b hb
        have h := hinv_1.2.2 b hb
        rw [hqi_eq, ← hordInL, List.take_length] at h; exact h
      sep_step -- acc := 0
      sep_step -- b := 0
      -- Loop 3: exclusive prefix sums in `cnt`.
      sep_while (fun (q : ℕ × ℕ × List ℕ × ℕ) =>
        (⟨[keysP, ordInP, ordOutP, cntP, I.m, I.kLen, I.col, I.nBkt, q.1, qi, qid, qv, q.2.1, q.2.2.2, 0],
          CountL3Inv I key q.1 q.2.1 q.2.2.1,
          55 * I.m + 35 * (I.nBkt - q.1) + 50,
          [Assn.list keysP I.keys, Assn.list ordInP I.ordIn, Assn.list ordOutP I.ordOut,
           Assn.list cntP q.2.2.1]⟩ : SInv))
        (fun q => I.nBkt - q.1)
        from (0, 0, qcnt, 0)
        with ⟨qb, qacc, qcnt3, qc⟩
      · -- Loop 3 body (`qb < I.nBkt`)
        have hqb_lt : qb < qcnt3.length := by rw [hinv_2.2.2.1]; exact hcond_1
        have hqcnt3P : cntP + qcnt3.length < 2 ^ w := by rw [hinv_2.2.2.1]; exact hcntP
        have hqc_eq : qcnt3[qb]'hqb_lt = bktCount key I.ordIn qb := by
          rw [← List.getD_eq_getElem _ _ hqb_lt]; exact hinv_2.2.2.2.2 qb le_rfl hcond_1
        have hacc_next_le : qacc + qcnt3[qb]'hqb_lt ≤ I.m := by
          rw [hinv_2.2.1, hqc_eq, ← hordInL]
          exact bktStart_add_bktCount_le hKeyLt hcond_1
        sep_step -- c := mem[cntP + b]
        sep_step -- mem[cntP + b] := acc
        sep_step -- acc := acc + c
        try subst acc
        sep_step -- b := b + 1
        refine ⟨by wr_omega, by rw [hinv_2.2.1, hqc_eq, bktStart_succ], by simp [hinv_2.2.2.1],
          fun b hb => ?_, fun b hb1 hb2 => ?_⟩
        · by_cases hbe : b = qb
          · subst hbe
            rw [List.getD_eq_getElem _ _ (by simp [hinv_2.2.2.1]; exact hcond_1),
              List.getElem_set_self, hinv_2.2.1]
          · rw [List.getD_eq_getElem _ _ (by simp [hinv_2.2.2.1]; wr_omega),
              List.getElem_set_ne (Ne.symm hbe),
              ← List.getD_eq_getElem _ _ (by rw [hinv_2.2.2.1]; wr_omega)]
            exact hinv_2.2.2.2.1 b (by wr_omega)
        · rw [List.getD_eq_getElem _ _ (by simp [hinv_2.2.2.1]; exact hb2),
            List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ _ (by rw [hinv_2.2.2.1]; exact hb2)]
          exact hinv_2.2.2.2.2 b (by wr_omega) hb2
      · -- After Loop 3: `qb = I.nBkt`, `qcnt3[b] = bktStart key I.ordIn b`
        have hqb_eq : qb = I.nBkt := by have := hinv_2.1; wr_omega
        sep_step -- i := 0
        -- Loop 4: stable scatter into `ordOut`.
        sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
          (⟨[keysP, ordInP, ordOutP, cntP, I.m, I.kLen, I.col, I.nBkt, qb, q.1, q.2.2.2.1,
              q.2.2.2.2.1, qacc, qc, q.2.2.2.2.2],
            CountL4Inv I key q.1 q.2.1 q.2.2.1,
            50 * (I.m - q.1) + 20,
            [Assn.list keysP I.keys, Assn.list ordInP I.ordIn, Assn.list ordOutP q.2.1,
             Assn.list cntP q.2.2.1]⟩ : SInv))
          (fun q => I.m - q.1)
          from (0, I.ordOut, qcnt3, qid, qv, 0)
          with ⟨si, sout, scnt, sid, sv, spos⟩
        · -- Loop 4 body (`si < I.m`)
          have hi_lt : si < I.ordIn.length := by rw [hordInL]; exact hcond_2
          have hid_mem : I.ordIn[si]'hi_lt ∈ I.ordIn := List.getElem_mem hi_lt
          have hid_lt : I.ordIn[si]'hi_lt < I.m := hIdLt _ hid_mem
          have hidx_lt : I.ordIn[si]'hi_lt * I.kLen + I.col < I.keys.length := by
            rw [hkeysL]
            have : (I.ordIn[si]'hi_lt + 1) * I.kLen ≤ I.m * I.kLen :=
              Nat.mul_le_mul_right I.kLen hid_lt
            rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
          have hv_eq : I.keys[I.ordIn[si]'hi_lt * I.kLen + I.col]'hidx_lt = key (I.ordIn[si]'hi_lt) :=
            (List.getD_eq_getElem I.keys 0 hidx_lt).symm
          have hv_lt : key (I.ordIn[si]'hi_lt) < I.nBkt := hKeyLt _ hid_mem
          have hv_cnt : key (I.ordIn[si]'hi_lt) < scnt.length := by rw [hinv_3.2.2.1]; exact hv_lt
          have hscntP : cntP + scnt.length < 2 ^ w := by rw [hinv_3.2.2.1]; exact hcntP
          have hsoutP : ordOutP + sout.length < 2 ^ w := by rw [hinv_3.2.1]; exact hordOutP
          have hmulW : I.ordIn[si]'hi_lt * I.kLen < 2 ^ w :=
            lt_of_le_of_lt (Nat.mul_le_mul_right I.kLen (le_of_lt hid_lt)) hmkW
          have hpos_eq : scnt[key (I.ordIn[si]'hi_lt)]'hv_cnt =
              bktStart key I.ordIn (key (I.ordIn[si]'hi_lt)) +
                bktCount key (I.ordIn.take si) (key (I.ordIn[si]'hi_lt)) := by
            rw [← List.getD_eq_getElem _ _ hv_cnt]; exact hinv_3.2.2.2.1 _ hv_lt
          have hcnt_succ_le : bktCount key (I.ordIn.take si) (key (I.ordIn[si]'hi_lt)) + 1 ≤
              bktCount key I.ordIn (key (I.ordIn[si]'hi_lt)) := by
            have hle := bktCount_take_le key I.ordIn (si + 1) (key (I.ordIn[si]'hi_lt))
            rwa [bktCount_take_succ key hi_lt, ite_eq_left rfl] at hle
          have hpos_lt : scnt[key (I.ordIn[si]'hi_lt)]'hv_cnt < sout.length := by
            rw [hpos_eq, hinv_3.2.1, ← hordInL]
            have h1 := bktStart_add_bktCount_le (key := key) hKeyLt hv_lt
            wr_omega
          sep_step -- id := mem[ordInP + i]
          try subst id
          sep_step -- v := mem[keysP + (id * kLen + col)]
          rw [hv_eq] at *
          try subst v
          sep_step -- pos := mem[cntP + v]
          try subst pos
          sep_step -- mem[ordOutP + pos] := id
          sep_step -- mem[cntP + v] := pos + 1
          sep_step -- i := i + 1
          wr_set pos := scnt[key (I.ordIn[si]'hi_lt)]'hv_cnt
          refine ⟨by wr_omega, by simp [hinv_3.2.1], by simp [hinv_3.2.2.1],
            fun b hb => ?_, fun b hb r hr => ?_⟩
          · rw [bktCount_take_succ key hi_lt]
            by_cases hbe : b = key (I.ordIn[si]'hi_lt)
            · subst hbe
              rw [List.getD_eq_getElem _ _ (by simp [hinv_3.2.2.1]; exact hv_lt),
                List.getElem_set_self, ite_eq_left rfl, hpos_eq]; wr_omega
            · rw [List.getD_eq_getElem _ _ (by simp [hinv_3.2.2.1]; exact hb),
                List.getElem_set_ne (Ne.symm hbe),
                ← List.getD_eq_getElem _ _ (by rw [hinv_3.2.2.1]; exact hb),
                hinv_3.2.2.2.1 b hb, ite_eq_right (Ne.symm hbe), Nat.add_zero]
          · -- Check `sout.set pos id` at `bktStart b + r`
            have hr_tot : r < bktCount key I.ordIn b :=
              lt_of_lt_of_le hr (bktCount_take_le key I.ordIn (si + 1) b)
            have hidx_b_lt : bktStart key I.ordIn b + r < sout.length := by
              rw [hinv_3.2.1, ← hordInL]
              have h1 := bktStart_add_bktCount_le (key := key) hKeyLt hb
              wr_omega
            rw [List.getD_eq_getElem _ _ (by simp; exact hidx_b_lt)]
            by_cases hbe : b = key (I.ordIn[si]'hi_lt)
            · subst hbe
              have hfilt := filter_take_succ key hi_lt (b := key (I.ordIn[si]'hi_lt))
              rw [ite_eq_left rfl] at hfilt
              have hcnt_old : bktCount key (I.ordIn.take (si + 1)) (key (I.ordIn[si]'hi_lt)) =
                  bktCount key (I.ordIn.take si) (key (I.ordIn[si]'hi_lt)) + 1 := by
                rw [bktCount_take_succ key hi_lt, ite_eq_left rfl]
              by_cases hreq : r = bktCount key (I.ordIn.take si) (key (I.ordIn[si]'hi_lt))
              · have hpeq : bktStart key I.ordIn (key (I.ordIn[si]'hi_lt)) + r = pos := by
                  rw [hpos_eq, hreq]
                simp only [hpeq, List.getElem_set_self]
                simp only [hfilt]
                rw [List.getElem_append_right (by rw [hreq]; exact le_rfl)]
                simp [bktCount, hreq]
              · have hr_old : r < bktCount key (I.ordIn.take si) (key (I.ordIn[si]'hi_lt)) := by wr_omega
                have hpne : pos ≠ bktStart key I.ordIn (key (I.ordIn[si]'hi_lt)) + r := by
                  rw [hpos_eq]; wr_omega
                rw [List.getElem_set_ne hpne, ← List.getD_eq_getElem _ _ hidx_b_lt,
                  hinv_3.2.2.2.2 _ hv_lt r hr_old]
                simp only [hfilt]
                rw [List.getElem_append_left hr_old]
            · have hfilt := filter_take_succ key hi_lt (b := b)
              rw [ite_eq_right (Ne.symm hbe), List.append_nil] at hfilt
              have hr_old : r < bktCount key (I.ordIn.take si) b := by
                rwa [bktCount_take_succ key hi_lt, ite_eq_right (Ne.symm hbe), Nat.add_zero] at hr
              -- Different buckets cannot collide!
              have hpne : pos ≠ bktStart key I.ordIn b + r := by
                rw [hpos_eq]
                rcases lt_or_gt_of_ne hbe with hlt_b | hgt_b
                · have hmono := bktStart_mono key I.ordIn (Nat.succ_le_of_lt hlt_b)
                  rw [bktStart_succ] at hmono
                  wr_omega
                · have hmono := bktStart_mono key I.ordIn (Nat.succ_le_of_lt hgt_b)
                  rw [bktStart_succ] at hmono
                  have hle_c := bktCount_take_le key I.ordIn si (key (I.ordIn[si]'hi_lt))
                  wr_omega
              rw [List.getElem_set_ne hpne, ← List.getD_eq_getElem _ _ hidx_b_lt,
                hinv_3.2.2.2.2 b hb r hr_old]
              simp only [hfilt]
              rfl
        · -- Loop 4 exit (`si = I.m`): `sout = stableBucketSort key I.nBkt I.ordIn`!
          have hsi_eq : si = I.m := by have := hinv_3.1; wr_omega
          have hsout_eq : sout = stableBucketSort key I.nBkt I.ordIn := by
            apply List.ext_getElem
            · rw [hinv_3.2.1, stableBucketSort_length hKeyLt, hordInL]
            · intro idx h1 h2
              obtain ⟨b, r, hb, hr, hidx_eq⟩ :=
                exists_bucket_offset (key := key) hKeyLt (by rw [hordInL]; have := hinv_3.2.1; wr_omega : idx < I.ordIn.length)
              have hr' : r < bktCount key (I.ordIn.take si) b := by
                rwa [hsi_eq, ← hordInL, List.take_length]
              have hget_out := hinv_3.2.2.2.2 b hb r hr'
              have htake : I.ordIn.take si = I.ordIn := by rw [hsi_eq, ← hordInL, List.take_length]
              have h0 : sout[idx]'h1 = sout.getD idx 0 := (List.getD_eq_getElem sout 0 h1).symm
              have h2' : bktStart key I.ordIn b + r < (stableBucketSort key I.nBkt I.ordIn).length :=
                hidx_eq ▸ h2
              have hgb := stableBucketSort_getElem hb hr h2'
              have hgb' : (stableBucketSort key I.nBkt I.ordIn)[bktStart key I.ordIn b + r]'h2' =
                  (stableBucketSort key I.nBkt I.ordIn)[idx]'h2 := by congr 1; exact hidx_eq.symm
              rw [h0, ← hgb', hgb, hidx_eq, hget_out]
              congr 1; exact congrArg (List.filter _) htake
          rw [hsout_eq]
          sep_run
          exact hinv_3.2.2.1
        · -- Initial Loop 4 invariant
          exact ⟨Nat.zero_le _, hordOutL, hinv_2.2.2.1,
            fun b hb => by rw [List.take_zero]; simp [bktCount]; exact hinv_2.2.2.2.1 b (by wr_omega),
            fun b _ r hr => by rw [List.take_zero] at hr; simp [bktCount] at hr⟩
      · -- Initial Loop 3 invariant
        exact ⟨Nat.zero_le _, by simp [bktStart], hinv_1.2.1,
          fun _ h => (Nat.not_lt_zero _ h).elim, fun b _ hb => hcnt_hist b hb⟩
    · -- Initial Loop 2 invariant
      exact ⟨Nat.zero_le _, by simp, fun b hb => by simp [bktCount, hb]⟩

/-! ## Procedure 3: Multi-pass LSD radix sort (`tubrRadixSort`) -/

/-- `kLen`-pass LSD radix sort of `m` items (`0 .. m - 1`) by their `kLen`-length key vectors
stored row-major in `keysP`, with every key entry `< nBkt`. Writes the sorted permutation of
`List.range m` into `ordP`. -/
wram_def tubrRadixSort (countPassP : ℕ) (keysP, ordP, tmpP, cntP, m, kLen, nBkt) {
  for i in 0 .. m {
    mem[ordP + i] := i
  }
  pass := 0
  while pass < kLen {
    col := kLen - 1 - pass
    u := countPassP(keysP, ordP, tmpP, cntP, m, kLen, col, nBkt)
    for i in 0 .. m {
      mem[ordP + i] := mem[tmpP + i]
    }
    pass := pass + 1
  }
  return 0
}

/-- Input bundle for `tubrRadixSortSpec`. -/
structure RadixSortIn where
  keys : List ℕ
  ord : List ℕ
  tmp : List ℕ
  cnt : List ℕ
  m : ℕ
  kLen : ℕ
  nBkt : ℕ

/-- Specification of `tubrRadixSort`. -/
def tubrRadixSortSpec (w : ℕ) : Spec RadixSortIn where
  pre := fun I args => ⨆ (keysP : ℕ) (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ),
    ⌜args = [keysP, ordP, tmpP, cntP, I.m, I.kLen, I.nBkt] ∧
      I.keys.length = I.m * I.kLen ∧ I.ord.length = I.m ∧ I.tmp.length = I.m ∧
      I.cnt.length = I.nBkt ∧
      (∀ id < I.m, ∀ c < I.kLen, I.keys.getD (id * I.kLen + c) 0 < I.nBkt) ∧
      keysP + I.keys.length < 2 ^ w ∧ ordP + I.m < 2 ^ w ∧
      tmpP + I.m < 2 ^ w ∧ cntP + I.nBkt < 2 ^ w ∧
      I.m < 2 ^ w ∧ I.kLen < 2 ^ w ∧ I.nBkt < 2 ^ w ∧ I.m * I.kLen < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list keysP I.keys * Assn.list ordP I.ord *
    Assn.list tmpP I.tmp * Assn.list cntP I.cnt
  post := fun I args r => ⨆ (keysP : ℕ) (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ)
      (ord' : List ℕ) (tmp' : List ℕ) (cnt' : List ℕ),
    ⌜args = [keysP, ordP, tmpP, cntP, I.m, I.kLen, I.nBkt] ∧ r = 0 ∧
      ord'.length = I.m ∧ tmp'.length = I.m ∧ cnt'.length = I.nBkt ∧
      ord'.Perm (List.range I.m) ∧
      ∀ p q, p < q → q < I.m →
        listLexLe (keyVecAt I.keys I.kLen (ord'.getD p 0))
          (keyVecAt I.keys I.kLen (ord'.getD q 0))⌝ *
    Assn.list keysP I.keys * Assn.list ordP ord' *
    Assn.list tmpP tmp' * Assn.list cntP cnt'

/-- Pass-loop invariant for `tubrRadixSort`. -/
def RadixPassInv (I : RadixSortIn) (pass : ℕ) (ord tmp cnt : List ℕ) : Prop :=
  pass ≤ I.kLen ∧ ord.length = I.m ∧ tmp.length = I.m ∧ cnt.length = I.nBkt ∧
  ord.Perm (List.range I.m) ∧
  ∀ r s, r < s → s < I.m →
    listLexLe (keySuffixAt I.keys I.kLen (I.kLen - pass) (ord.getD r 0))
      (keySuffixAt I.keys I.kLen (I.kLen - pass) (ord.getD s 0))

set_option maxHeartbeats 800000 in
theorem tubrRadixSort_meets {w : ℕ} {p : Program} {f countPassP : ℕ}
    (hp : p.procs[f]? = some (tubrRadixSort countPassP))
    (hcp : Meets w p countPassP ((tubrCountPassSpec w).withCost fun I _ => 110 * I.m + 80 * I.nBkt + 160)) :
    Meets w p f ((tubrRadixSortSpec w).withCost fun I _ =>
      (150 * I.m + 90 * I.nBkt + 240) * (I.kLen + 1) + 80) := by
  sep_enter I with hkeysL hordL htmpL hcntL hKeyLt
    hkeysP hordP htmpP hcntP hmW hkW hnW hmkW h1W
  -- Loop 1: initialize `ord[i] := i`.
  -- Registers: [keysP, ordP, tmpP, cntP, m, kLen, nBkt, i, pass, col, u]
  sep_for fun i =>
    ⟨[keysP, ordP, tmpP, cntP, I.m, I.kLen, I.nBkt, i, 0, 0, 0],
     i ≤ I.m,
     (150 * I.m + 90 * I.nBkt + 240) * I.kLen + 20 * (I.m - i) + 60,
     [Assn.list keysP I.keys, Assn.list ordP ((List.range I.m).take i ++ I.ord.drop i),
      Assn.list tmpP I.tmp, Assn.list cntP I.cnt]⟩
  · -- Init loop body
    sep_run
    exact set_take_append_drop (by simp; exact hhi) (by simp [hordL]) (by simp)
  · -- After init loop: `ord = List.range I.m`.
    have hord0 : (List.range I.m).take I.m ++ I.ord.drop I.m = List.range I.m := by
      rw [List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    rw [hord0]
    sep_step -- pass := 0
    sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      (⟨[keysP, ordP, tmpP, cntP, I.m, I.kLen, I.nBkt, q.2.2.2.2.1, q.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
        RadixPassInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1,
        (150 * I.m + 90 * I.nBkt + 240) * (I.kLen - q.1) + 30,
        [Assn.list keysP I.keys, Assn.list ordP q.2.1, Assn.list tmpP q.2.2.1, Assn.list cntP q.2.2.2.1]⟩ : SInv))
      (fun q => I.kLen - q.1)
      from (0, List.range I.m, I.tmp, I.cnt, I.m, 0, 0)
      with ⟨qpass, qord, qtmp, qcnt, qi_old, qcol, qres⟩
    · -- Pass body (`qpass < I.kLen`)
      have hcol_lt : I.kLen - 1 - qpass < I.kLen := by wr_omega
      have hqordL : qord.length = I.m := hinv_1.2.1
      have hqtmpL : qtmp.length = I.m := hinv_1.2.2.1
      have hqcntL : qcnt.length = I.nBkt := hinv_1.2.2.2.1
      have hIdLt : ∀ id ∈ qord, id < I.m := fun id hid =>
        List.mem_range.mp (hinv_1.2.2.2.2.1.subset hid)
      have hKeyLt_col : ∀ id ∈ qord, I.keys.getD (id * I.kLen + (I.kLen - 1 - qpass)) 0 < I.nBkt :=
        fun id hid => hKeyLt id (hIdLt id hid) (I.kLen - 1 - qpass) hcol_lt
      sep_step -- col := kLen - 1 - pass
      -- Call `countPassP`.
      sep_step from (CountPassIn.mk I.keys qord qtmp qcnt I.m I.kLen (I.kLen - 1 - qpass) I.nBkt)
      wr_set newOrd := stableBucketSort (fun id => I.keys.getD (id * I.kLen + (I.kLen - 1 - qpass)) 0) I.nBkt qord
      have hnewLen : newOrd.length = I.m := by
        rw [stableBucketSort_length hKeyLt_col, hinv_1.2.1]
      have hnewPerm : newOrd.Perm (List.range I.m) :=
        (stableBucketSort_perm hKeyLt_col).trans hinv_1.2.2.2.2.1
      have hnewSorted : ∀ r s, r < s → s < I.m →
          listLexLe (keySuffixAt I.keys I.kLen (I.kLen - (qpass + 1)) (newOrd.getD r 0))
            (keySuffixAt I.keys I.kLen (I.kLen - (qpass + 1)) (newOrd.getD s 0)) := by
        intro r s hrs hs
        have hcol_eq : I.kLen - (qpass + 1) = I.kLen - 1 - qpass := by wr_omega
        have hcol_succ : I.kLen - 1 - qpass + 1 = I.kLen - qpass := by wr_omega
        have hid_r : newOrd.getD r 0 < I.m := by
          have hm : newOrd.getD r 0 ∈ newOrd := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          exact List.mem_range.mp (hnewPerm.subset hm)
        have hid_s : newOrd.getD s 0 < I.m := by
          have hm : newOrd.getD s 0 ∈ newOrd := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          exact List.mem_range.mp (hnewPerm.subset hm)
        have hlt_r : newOrd.getD r 0 * I.kLen + (I.kLen - 1 - qpass) < I.keys.length := by
          rw [hkeysL]
          have : (newOrd.getD r 0 + 1) * I.kLen ≤ I.m * I.kLen :=
            Nat.mul_le_mul_right I.kLen hid_r
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hlt_s : newOrd.getD s 0 * I.kLen + (I.kLen - 1 - qpass) < I.keys.length := by
          rw [hkeysL]
          have : (newOrd.getD s 0 + 1) * I.kLen ≤ I.m * I.kLen :=
            Nat.mul_le_mul_right I.kLen hid_s
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        rw [hcol_eq, keySuffixAt_cons' hcol_lt hlt_r, keySuffixAt_cons' hcol_lt hlt_s, hcol_succ]
        exact stableBucketSort_sorted hKeyLt_col
          (fun p q hpq hq => hinv_1.2.2.2.2.2 p q hpq (by wr_omega))
          r s hrs (hnewLen.symm ▸ hs)
      -- Copy `tmp` (which holds `newOrd`) back to `ord`.
      sep_for fun i =>
        ⟨[keysP, ordP, tmpP, cntP, I.m, I.kLen, I.nBkt, i, qpass, I.kLen - 1 - qpass, 0],
         i ≤ I.m,
         (150 * I.m + 90 * I.nBkt + 240) * (I.kLen - (qpass + 1)) + 15 * (I.m - i) + 40,
         [Assn.list keysP I.keys, Assn.list ordP (newOrd.take i ++ qord.drop i),
          Assn.list tmpP newOrd, Assn.list cntP cnt']⟩
      · -- Copy loop body
        have hordP' : ordP + (newOrd.take i ++ qord.drop i).length < 2 ^ w := by
          simp [hnewLen, hinv_1.2.1]; wr_omega
        have htmpP' : tmpP + newOrd.length < 2 ^ w := by rw [hnewLen]; exact htmpP
        sep_run
        exact set_take_append_drop (by wr_omega) (by wr_omega) rfl
      · -- After copy loop: `ord = newOrd`.
        have hcopy_done : newOrd.take I.m ++ qord.drop I.m = newOrd := by
          rw [List.take_of_length_le (by wr_omega), List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
        rw [hcopy_done]
        sep_step -- pass := pass + 1
        exact ⟨by wr_omega, hnewLen, hnewLen, ‹_›, hnewPerm, hnewSorted⟩
    · -- Outer pass loop exit (`qpass = I.kLen`)
      have hpass_eq : qpass = I.kLen := by have := hinv_1.1; wr_omega
      sep_run
      · exact hinv_1.2.1
      · exact hinv_1.2.2.1
      · exact hinv_1.2.2.2.1
      · exact hinv_1.2.2.2.2.1
      · intro r s hrs hs
        have h := hinv_1.2.2.2.2.2 r s hrs hs
        rwa [hpass_eq, Nat.sub_self, keySuffixAt_zero, keySuffixAt_zero] at h
    · -- Initial pass loop invariant
      refine ⟨Nat.zero_le _, by simp, htmpL, hcntL, List.Perm.refl _, fun r s _ _ => ?_⟩
      simp [keySuffixAt_kLen, listLexLe]

end MinorDecomp
