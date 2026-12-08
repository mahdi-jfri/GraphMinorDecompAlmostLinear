module

public import MinorDecomp.Wall.Lemma131EmitEncode
import MinorDecomp.Wram.FastArithHook

/-!
# Generic Linear-Time Counting-Sort Bucketing (`bucketByOwner`) for Lemma 13.1

Given an owner table `owner[0 .. m - 1]` with values in `0 .. k` (`0` = unowned, `t + 1` = bucket
`t < k`), partitions `{e < m | owner[e] > 0}` into `k` strictly increasing CSR buckets
`bucketList owner m t = (List.range m).filter (fun e => decide (owner.getD e 0 = t + 1))`
in `O(k + m + 1)` deterministic Word-RAM time (used for both `R_sph` and `R_work` cell edges in
Lemma 13.1, Section 13):

- `countBuckets`: counts bucket sizes into `bCur` (`O(m + 1)`).
- `prefixSumBuckets`: computes CSR offsets `bOff` and initial write cursors `bCur` (`O(k + 1)`).
- `scatterBuckets`: scatters items `0 .. m - 1` into `bData` in increasing order (`O(m + 1)`).
- `bucketByOwner`: driver returning `total = start (bucketList owner m) k ≤ m` with
  `Assn.adj pBOff pBData k (bucketList owner m) * Assn.free (pBData + total) (m - total)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Counting-Sort Model and CSR Bridge -/

@[expose] public section

/-- Elements `e < n` belonging to bucket `t` (`owner[e] = t + 1`). -/
def bucketList (owner : List ℕ) (n t : ℕ) : List ℕ :=
  (List.range n).filter (fun e => decide (owner.getD e 0 = t + 1))

/-- Bucket count array after scanning `0 .. n - 1`. -/
def bucketCounts (owner : List ℕ) (k n : ℕ) : List ℕ :=
  (List.range k).map fun t => (bucketList owner n t).length

/-- Scatter write-cursor array after scattering `0 .. n - 1`. -/
def scatterCursors (owner : List ℕ) (k m n : ℕ) : List ℕ :=
  (List.range k).map fun t => start (bucketList owner m) t + (bucketList owner n t).length

/-- Scatter output buffer after scattering `0 .. n - 1`. -/
def scatterData (owner : List ℕ) (k m : ℕ) : ℕ → List ℕ
  | 0 => List.replicate m 0
  | n + 1 =>
    let prev := scatterData owner k m n
    let ow := owner.getD n 0
    if ow = 0 then prev
    else prev.set (start (bucketList owner m) (ow - 1) + (bucketList owner n (ow - 1)).length) n

end

lemma bucketList_succ (owner : List ℕ) (n t : ℕ) :
    bucketList owner (n + 1) t =
      if owner.getD n 0 = t + 1 then bucketList owner n t ++ [n] else bucketList owner n t := by
  by_cases h : owner.getD n 0 = t + 1 <;>
    simp only [bucketList, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      h, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, List.append_nil]

lemma bucketList_mono_len (owner : List ℕ) {a b : ℕ} (hab : a ≤ b) (t : ℕ) :
    (bucketList owner a t).length ≤ (bucketList owner b t).length := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i n _
    rw [bucketList_succ]
    split_ifs
    · rw [List.length_append, List.length_singleton]; wr_omega
    · exact ih

lemma bucketCounts_length (owner : List ℕ) (k n : ℕ) :
    (bucketCounts owner k n).length = k := by simp [bucketCounts]

lemma scatterCursors_length (owner : List ℕ) (k m n : ℕ) :
    (scatterCursors owner k m n).length = k := by simp [scatterCursors]

lemma scatterData_length (owner : List ℕ) (k m n : ℕ) :
    (scatterData owner k m n).length = m := by
  induction n with
  | zero => simp [scatterData]
  | succ n ih => simp only [scatterData]; split_ifs <;> simp [ih]

public lemma start_bucketList_le (owner : List ℕ) (k m : ℕ) :
    start (bucketList owner m) k ≤ m := by
  have hsum : ∀ n, start (bucketList owner n) k ≤ n := by
    intro n
    induction n with
    | zero =>
      have hz : ∀ j, start (bucketList owner 0) j = 0 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [start_succ, ih]; simp [bucketList]
      exact Nat.le_of_eq (hz k)
    | succ n ih =>
      have hstep : ∀ j, start (bucketList owner (n + 1)) j ≤
          start (bucketList owner n) j + if 0 < owner.getD n 0 ∧ owner.getD n 0 ≤ j then 1 else 0 := by
        intro j
        induction j with
        | zero => simp [start]
        | succ j ihj =>
          rw [start_succ, start_succ, bucketList_succ]
          by_cases h : owner.getD n 0 = j + 1
          · have hno : ¬ (0 < owner.getD n 0 ∧ owner.getD n 0 ≤ j) := by wr_omega
            have hyes : 0 < owner.getD n 0 ∧ owner.getD n 0 ≤ j + 1 := by wr_omega
            rw [ite_eq_left h, List.length_append, List.length_singleton, ite_eq_left hyes]
            rw [ite_eq_right hno] at ihj; wr_omega
          · rw [ite_eq_right h]
            by_cases hlt : 0 < owner.getD n 0 ∧ owner.getD n 0 ≤ j
            · have hlt1 : 0 < owner.getD n 0 ∧ owner.getD n 0 ≤ j + 1 := by wr_omega
              rw [ite_eq_left hlt1]; rw [ite_eq_left hlt] at ihj; wr_omega
            · have hlt1 : ¬ (0 < owner.getD n 0 ∧ owner.getD n 0 ≤ j + 1) := by wr_omega
              rw [ite_eq_right hlt1]; rw [ite_eq_right hlt] at ihj; wr_omega
      have hk := hstep k
      split_ifs at hk <;> wr_omega
  exact hsum m

private lemma start_lt_of_lt_bucket {f : ℕ → List ℕ} {k t j : ℕ}
    (ht : t < k) (hj : j < (f t).length) : start f t + j < start f k := by
  have h1 : start f t + (f t).length = start f (t + 1) := (start_succ f t).symm
  have h2 : start f (t + 1) ≤ start f k := start_mono f (by wr_omega)
  wr_omega

private lemma targets_eq_flatMap (f : ℕ → List ℕ) (k : ℕ) :
    targets k f = (List.range k).flatMap f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold targets at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma targets_len (f : ℕ → List ℕ) (k : ℕ) : (targets k f).length = start f k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [targets_eq_flatMap, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, ← targets_eq_flatMap, ih, start_succ]

private lemma targets_getElem_at (f : ℕ → List ℕ) :
    ∀ k t (ht : t < k) j (hj : j < (f t).length),
      (targets k f)[start f t + j]'(by rw [targets_len]; exact start_lt_of_lt_bucket ht hj) = (f t)[j]'hj := by
  intro k
  induction k with
  | zero => intro t ht; wr_omega
  | succ m ih =>
    intro t ht j hj
    have hsp : targets (m + 1) f = targets m f ++ f m := by
      rw [targets_eq_flatMap, targets_eq_flatMap, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases htm : t < m
    · have hlt : start f t + j < (targets m f).length := by
        rw [targets_len]; exact start_lt_of_lt_bucket htm hj
      simp only [hsp]
      rw [List.getElem_append_left hlt]
      exact ih t htm j hj
    · have heq : t = m := by wr_omega
      subst heq
      simp only [hsp]
      rw [List.getElem_append_right (by rw [targets_len]; wr_omega)]
      simp [targets_len]

private lemma exists_bucket_of_lt_start (f : ℕ → List ℕ) :
    ∀ k p, p < start f k → ∃ t < k, ∃ j, j < (f t).length ∧ p = start f t + j := by
  intro k
  induction k with
  | zero => intro p hp; simp [start] at hp
  | succ m ih =>
    intro p hp
    rw [start_succ] at hp
    by_cases hlt : p < start f m
    · obtain ⟨t, ht, j, hj, rfl⟩ := ih p hlt
      exact ⟨t, by wr_omega, j, hj, rfl⟩
    · exact ⟨m, Nat.lt_succ_self m, p - start f m, by wr_omega, by wr_omega⟩

private lemma scatterData_full_eq (owner : List ℕ) (k m : ℕ)
    (howLe : ∀ e < m, owner.getD e 0 ≤ k) :
    let f := bucketList owner m
    scatterData owner k m m = targets k f ++ List.replicate (m - start f k) 0 := by
  intro f
  have hinv : ∀ n (hn : n ≤ m),
      (∀ t (ht : t < k), ∀ j (hj : j < (bucketList owner n t).length),
        (scatterData owner k m n)[start f t + j]'(by
          rw [scatterData_length]
          have hle := bucketList_mono_len owner hn t
          have h1 := start_lt_of_lt_bucket (f := f) ht (Nat.lt_of_lt_of_le hj hle)
          exact Nat.lt_of_lt_of_le h1 (start_bucketList_le owner k m)) =
        (bucketList owner n t)[j]'hj) ∧
      (∀ p (hp : p < m), start f k ≤ p →
        (scatterData owner k m n)[p]'(by rw [scatterData_length]; exact hp) = 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun t _ j hj => by simp [bucketList] at hj, fun p hp _ => by simp [scatterData]⟩
    | succ r ih =>
      intro hr
      obtain ⟨ihB, ihT⟩ := ih (by wr_omega)
      have hlen_r := scatterData_length owner k m r
      by_cases how0 : owner.getD r 0 = 0
      · have hsd : scatterData owner k m (r + 1) = scatterData owner k m r := by
          simp only [scatterData, ite_eq_left how0]
        constructor
        · intro t ht j hj
          have hbl : bucketList owner (r + 1) t = bucketList owner r t := by
            rw [bucketList_succ, ite_eq_right (by wr_omega)]
          simp only [hsd]
          have hj' : j < (bucketList owner r t).length := hbl ▸ hj
          have := ihB t ht j hj'
          simpa only [hbl] using this
        · intro p hp hge; simp only [hsd]; exact ihT p hp hge
      · let b := owner.getD r 0 - 1
        have hbk : b < k := by have := howLe r (by wr_omega); wr_omega
        have how_eq : owner.getD r 0 = b + 1 := by wr_omega
        have hsd : scatterData owner k m (r + 1) =
            (scatterData owner k m r).set (start f b + (bucketList owner r b).length) r := by
          simp only [scatterData, ite_eq_right how0, b]; rfl
        have hbl_b : bucketList owner (r + 1) b = bucketList owner r b ++ [r] := by
          rw [bucketList_succ, ite_eq_left how_eq]
        have hfb_len : (f b).length = (bucketList owner m b).length := rfl
        constructor
        · intro t ht j hj
          by_cases htb : t = b
          · subst htb
            have hle_b := bucketList_mono_len owner hr b
            rw [hbl_b, List.length_append, List.length_singleton] at hle_b
            have hidx_lt : start f b + (bucketList owner r b).length < m :=
              Nat.lt_of_lt_of_le (start_lt_of_lt_bucket ht (by rw [hfb_len]; wr_omega)) (start_bucketList_le owner k m)
            by_cases hlast : j = (bucketList owner r b).length
            · subst hlast
              simp only [hsd]
              rw [List.getElem_set_self]
              simp [hbl_b]
            · have hj_r : j < (bucketList owner r b).length := by
                rw [hbl_b, List.length_append, List.length_singleton] at hj; wr_omega
              simp only [hsd]
              rw [List.getElem_set_ne (by wr_omega)]
              rw [ihB b ht j hj_r]
              have : (bucketList owner r b ++ [r])[j]'(by simp; wr_omega) = (bucketList owner r b)[j]'hj_r :=
                List.getElem_append_left hj_r
              simpa only [hbl_b] using this.symm
          · have hbl_t : bucketList owner (r + 1) t = bucketList owner r t := by
              rw [bucketList_succ, ite_eq_right (by wr_omega)]
            have hj_r : j < (bucketList owner r t).length := hbl_t ▸ hj
            have hft_len : (f t).length = (bucketList owner m t).length := rfl
            have hne_idx : start f b + (bucketList owner r b).length ≠ start f t + j := by
              by_cases hlt : b < t
              · have hle_b := bucketList_mono_len owner hr b
                rw [hbl_b, List.length_append, List.length_singleton] at hle_b
                have h1 : start f b + (f b).length = start f (b + 1) := (start_succ f b).symm
                have h2 : start f (b + 1) ≤ start f t := start_mono f (by wr_omega)
                wr_omega
              · have hlt2 : t < b := by wr_omega
                have hle_t := bucketList_mono_len owner (by wr_omega : r ≤ m) t
                have h1 : start f t + (f t).length = start f (t + 1) := (start_succ f t).symm
                have h2 : start f (t + 1) ≤ start f b := start_mono f (by wr_omega)
                wr_omega
            simp only [hsd]
            rw [List.getElem_set_ne hne_idx]
            simpa only [hbl_t] using ihB t ht j hj_r
        · intro p hp hge
          simp only [hsd]
          have hle_b := bucketList_mono_len owner hr b
          rw [hbl_b, List.length_append, List.length_singleton] at hle_b
          have hidx_lt : start f b + (bucketList owner r b).length < start f k :=
            start_lt_of_lt_bucket hbk (by rw [hfb_len]; wr_omega)
          rw [List.getElem_set_ne (by wr_omega)]
          exact ihT p hp hge
  obtain ⟨hB, hT⟩ := hinv m le_rfl
  have hst_le : start f k ≤ m := start_bucketList_le owner k m
  apply List.ext_getElem
  · rw [scatterData_length, List.length_append, targets_len, List.length_replicate]; wr_omega
  · intro p hp1 hp2
    have hp : p < m := by rw [scatterData_length] at hp1; exact hp1
    by_cases hlt : p < start f k
    · obtain ⟨t, ht, j, hj, rfl⟩ := exists_bucket_of_lt_start f k p hlt
      rw [List.getElem_append_left (by rw [targets_len]; exact hlt),
          targets_getElem_at f k t ht j hj]
      exact hB t ht j hj
    · rw [List.getElem_append_right (by rw [targets_len]; wr_omega), List.getElem_replicate]
      exact hT p hp (by wr_omega)

/-! ## 2. `countBuckets`: Pass 1 (`O(m + 1)`) -/

@[expose] public section

wram_def countBuckets (owner, m, bCur) {
  for e in 0 .. m {
    ow := mem[owner + e]
    if ow == 0 {
      tmp := 0
    } else {
      b := ow - 1
      c := mem[bCur + b]
      mem[bCur + b] := c + 1
    }
  }
  return 0
}

def countBucketsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (owner, k) args =>
    ⨆ (pOw : ℕ) (pCur : ℕ),
      ⌜args = [pOw, owner.length, pCur] ∧
        (∀ e < owner.length, owner.getD e 0 ≤ k) ∧
        pOw + owner.length < 2 ^ w ∧ pCur + k < 2 ^ w ∧ owner.length < 2 ^ w⌝ *
      Assn.list pOw owner * Assn.free pCur k
  post := fun (owner, k) args ret =>
    ⨆ (pOw : ℕ) (pCur : ℕ),
      ⌜args = [pOw, owner.length, pCur] ∧ ret = 0⌝ *
      Assn.list pOw owner * Assn.list pCur (bucketCounts owner k owner.length)

def countBucketsCost (m : ℕ) : ℕ := 80 * m + 30

end

public theorem countBuckets_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some countBuckets) :
    Meets w p f ((countBucketsSpec w).withCost fun x _ => countBucketsCost x.1.length) := by
  sep_enter ⟨owner, k⟩ with howLe hpOw hpCur hmW
  dsimp only [countBucketsCost]
  have hinit : Assn.free pCur k = Assn.list pCur (bucketCounts owner k 0) := by
    simp [Assn.free, bucketCounts, bucketList]
  sep_apply hinit
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pOw, owner.length, pCur, e, st.1, st.2.1, st.2.2.1, st.2.2.2],
     e ≤ owner.length,
     65 * (owner.length - e) + 12,
     [Assn.list pOw owner, Assn.list pCur (bucketCounts owner k e)]⟩) with st
  · have he : e < owner.length := by wr_omega
    have hcur_l : (bucketCounts owner k e).length = k := bucketCounts_length owner k e
    have how_g : owner[e]'he = owner.getD e 0 := (List.getD_eq_getElem _ _ he).symm
    have how_le : owner.getD e 0 ≤ k := howLe e he
    sep_step; (try subst ow); rw [how_g]
    sep_step -- if ow == 0
    · have hsame : bucketCounts owner k (e + 1) = bucketCounts owner k e := by
        apply List.ext_getElem
        · simp [bucketCounts]
        · intro t h1 h2
          simp only [bucketCounts, List.getElem_map, List.getElem_range]
          rw [bucketList_succ, ite_eq_right (by wr_omega)]
      rw [hsame]; sep_step
    · have hb_lt : owner.getD e 0 - 1 < k := by wr_omega
      let b0 := owner.getD e 0 - 1
      have hbc_g : (bucketCounts owner k e)[b0]'(by rw [hcur_l]; exact hb_lt) =
          (bucketList owner e b0).length := by simp [bucketCounts]
      have hbl_le : (bucketList owner e b0).length ≤ e := by
        simpa [bucketList] using List.length_filter_le _ (List.range e)
      have hset : (bucketCounts owner k e).set b0 ((bucketList owner e b0).length + 1) =
          bucketCounts owner k (e + 1) := by
        apply List.ext_getElem
        · simp [bucketCounts]
        · intro t h1 h2
          have ht : t < k := by simpa [bucketCounts] using h2
          by_cases htb : t = b0
          · subst htb
            rw [List.getElem_set_self]
            simp only [bucketCounts, List.getElem_map, List.getElem_range]
            rw [bucketList_succ, ite_eq_left (by wr_omega), List.length_append, List.length_singleton]
          · rw [List.getElem_set_ne (Ne.symm htb)]
            simp only [bucketCounts, List.getElem_map, List.getElem_range]
            rw [bucketList_succ, ite_eq_right (by wr_omega)]
      sep_step; try subst b
      sep_step; (try subst c); rw [hbc_g]
      sep_step
  · sep_step

/-! ## 3. `prefixSumBuckets`: Pass 2 (`O(k + 1)`) -/

@[expose] public section

wram_def prefixSumBuckets (k, bCur, bOff) {
  acc := 0
  for t in 0 .. k {
    mem[bOff + t] := acc
    c := mem[bCur + t]
    mem[bCur + t] := acc
    acc := acc + c
  }
  mem[bOff + k] := acc
  return acc
}

def prefixSumBucketsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (owner, k) args =>
    ⨆ (pCur : ℕ) (pOff : ℕ),
      ⌜args = [k, pCur, pOff] ∧
        pCur + k < 2 ^ w ∧ pOff + k + 1 < 2 ^ w ∧ owner.length < 2 ^ w⌝ *
      Assn.list pCur (bucketCounts owner k owner.length) * Assn.free pOff (k + 1)
  post := fun (owner, k) args ret =>
    let f := bucketList owner owner.length
    ⨆ (pCur : ℕ) (pOff : ℕ),
      ⌜args = [k, pCur, pOff] ∧ ret = start f k⌝ *
      Assn.list pCur (scatterCursors owner k owner.length 0) *
      Assn.list pOff (offsets k f)

def prefixSumBucketsCost (k : ℕ) : ℕ := 65 * k + 40

end

public theorem prefixSumBuckets_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some prefixSumBuckets) :
    Meets w p f ((prefixSumBucketsSpec w).withCost fun x _ => prefixSumBucketsCost x.2) := by
  sep_enter ⟨owner, k⟩ with hpCur hpOff hmW
  dsimp only [prefixSumBucketsCost]
  let g := bucketList owner owner.length
  let D := List.replicate (k + 1) 0
  have hDlen : D.length = k + 1 := List.length_replicate
  have hinitO : Assn.free pOff (k + 1) = Assn.list pOff ((List.range 0).map (start g) ++ D.drop 0) := by
    simp [Assn.free, D]
  have hinitC : Assn.list pCur (bucketCounts owner k owner.length) =
      Assn.list pCur ((List.range 0).map (start g) ++ (bucketCounts owner k owner.length).drop 0) := by
    simp
  sep_apply hinitO; sep_apply hinitC
  sep_step -- acc := 0
  sep_for (fun t (c_t : ℕ) =>
    ⟨[k, pCur, pOff, start g t, t, c_t],
     t ≤ k,
     50 * (k - t) + 18,
     [Assn.list pCur ((List.range t).map (start g) ++ (bucketCounts owner k owner.length).drop t),
      Assn.list pOff ((List.range t).map (start g) ++ D.drop t)]⟩) with c_t
  · have ht : t < k := by wr_omega
    have hcurO_l : ((List.range t).map (start g) ++ D.drop t).length = k + 1 := by simp [hDlen]; wr_omega
    have hcurC_l : ((List.range t).map (start g) ++ (bucketCounts owner k owner.length).drop t).length = k := by
      simp [bucketCounts_length]; wr_omega
    have hbc_g : ((List.range t).map (start g) ++ (bucketCounts owner k owner.length).drop t)[t]'(by rw [hcurC_l]; exact ht) =
        (g t).length := by
      rw [List.getElem_append_right (by simp), List.getElem_drop]
      simp [bucketCounts, g]
    have hst_next : start g t + (g t).length = start g (t + 1) := (start_succ g t).symm
    have hst_le : start g (t + 1) ≤ owner.length :=
      le_trans (start_mono g (by wr_omega : t + 1 ≤ k)) (start_bucketList_le owner k owner.length)
    have hsetO : ((List.range t).map (start g) ++ D.drop t).set t (start g t) =
        (List.range (t + 1)).map (start g) ++ D.drop (t + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (List.range t).map (start g)) (i := t)
        (v := start g t) (by simp) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; simp [List.range_succ]
    have hsetC : ((List.range t).map (start g) ++ (bucketCounts owner k owner.length).drop t).set t (start g t) =
        (List.range (t + 1)).map (start g) ++ (bucketCounts owner k owner.length).drop (t + 1) := by
      have h1 := list_set_pref_at_emit (D := bucketCounts owner k owner.length)
        (pref := (List.range t).map (start g)) (i := t) (v := start g t) (by simp) (by rw [bucketCounts_length]; exact ht)
      rw [h1]; congr 1; simp [List.range_succ]
    sep_step; rw [hsetO]
    sep_step; (try subst c); rw [hbc_g]
    sep_step; rw [hsetC]
    sep_step
  · have hcurO_l : ((List.range k).map (start g) ++ D.drop k).length = k + 1 := by simp [hDlen]
    have hsetO_fin : ((List.range k).map (start g) ++ D.drop k).set k (start g k) = offsets k g := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (List.range k).map (start g)) (i := k)
        (v := start g k) (by simp) (by rw [hDlen]; wr_omega)
      rw [h1]; simp [offsets, D, List.range_succ]
    have hcurC_fin : (List.range k).map (start g) ++ (bucketCounts owner k owner.length).drop k =
        scatterCursors owner k owner.length 0 := by
      simp [scatterCursors, bucketCounts_length, bucketList, g]
    rw [hcurC_fin]
    sep_step; rw [hsetO_fin]
    sep_step

/-! ## 4. `scatterBuckets` & `bucketByOwner`: Pass 3 and Driver (`O(k + m + 1)`) -/

@[expose] public section

wram_def scatterBuckets (owner, m, bCur, bData) {
  for e in 0 .. m {
    ow := mem[owner + e]
    if ow == 0 {
      tmp := 0
    } else {
      b := ow - 1
      p := mem[bCur + b]
      mem[bData + p] := e
      mem[bCur + b] := p + 1
    }
  }
  return 0
}

def scatterBucketsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (owner, k) args =>
    ⨆ (pOw : ℕ) (pCur : ℕ) (pData : ℕ),
      ⌜args = [pOw, owner.length, pCur, pData] ∧
        (∀ e < owner.length, owner.getD e 0 ≤ k) ∧
        pOw + owner.length < 2 ^ w ∧ pCur + k < 2 ^ w ∧ pData + owner.length < 2 ^ w⌝ *
      Assn.list pOw owner * Assn.list pCur (scatterCursors owner k owner.length 0) *
      Assn.free pData owner.length
  post := fun (owner, k) args ret =>
    let f := bucketList owner owner.length
    ⨆ (pOw : ℕ) (pCur : ℕ) (pData : ℕ),
      ⌜args = [pOw, owner.length, pCur, pData] ∧ ret = 0⌝ *
      Assn.list pOw owner * Assn.list pCur (scatterCursors owner k owner.length owner.length) *
      Assn.list pData (targets k f) * Assn.free (pData + start f k) (owner.length - start f k)

def scatterBucketsCost (m : ℕ) : ℕ := 95 * m + 30

end

public theorem scatterBuckets_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some scatterBuckets) :
    Meets w p f ((scatterBucketsSpec w).withCost fun x _ => scatterBucketsCost x.1.length) := by
  sep_enter ⟨owner, k⟩ with howLe hpOw hpCur hpData
  dsimp only [scatterBucketsCost]
  have hinitD : Assn.free pData owner.length = Assn.list pData (scatterData owner k owner.length 0) := rfl
  sep_apply hinitD
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pOw, owner.length, pCur, pData, e, st.1, st.2.1, st.2.2.1, st.2.2.2],
     e ≤ owner.length,
     80 * (owner.length - e) + 12,
     [Assn.list pOw owner, Assn.list pCur (scatterCursors owner k owner.length e),
      Assn.list pData (scatterData owner k owner.length e)]⟩) with st
  · have he : e < owner.length := by wr_omega
    have hcur_l : (scatterCursors owner k owner.length e).length = k := scatterCursors_length owner k owner.length e
    have hdat_l : (scatterData owner k owner.length e).length = owner.length := scatterData_length owner k owner.length e
    have how_g : owner[e]'he = owner.getD e 0 := (List.getD_eq_getElem _ _ he).symm
    have how_le : owner.getD e 0 ≤ k := howLe e he
    sep_step; (try subst ow); rw [how_g]
    sep_step -- if ow == 0
    · have hc1 : scatterCursors owner k owner.length (e + 1) = scatterCursors owner k owner.length e := by
        apply List.ext_getElem
        · simp [scatterCursors]
        · intro t h1 h2
          simp only [scatterCursors, List.getElem_map, List.getElem_range]
          rw [bucketList_succ, ite_eq_right (by wr_omega)]
      have hd1 : scatterData owner k owner.length (e + 1) = scatterData owner k owner.length e := by
        simp only [scatterData, ite_eq_left hcond]
      rw [hc1, hd1]; sep_step
    · let b0 := owner.getD e 0 - 1
      have hb_lt : b0 < k := by wr_omega
      have hp_g : (scatterCursors owner k owner.length e)[b0]'(by rw [hcur_l]; exact hb_lt) =
          start (bucketList owner owner.length) b0 + (bucketList owner e b0).length := by
        simp [scatterCursors]
      have hp_lt : start (bucketList owner owner.length) b0 + (bucketList owner e b0).length < owner.length := by
        have hbl : bucketList owner (e + 1) b0 = bucketList owner e b0 ++ [e] := by
          rw [bucketList_succ, ite_eq_left (by wr_omega)]
        have hle := bucketList_mono_len owner (show e + 1 ≤ owner.length by wr_omega) b0
        rw [hbl, List.length_append, List.length_singleton] at hle
        exact Nat.lt_of_lt_of_le (start_lt_of_lt_bucket hb_lt (by wr_omega)) (start_bucketList_le owner k owner.length)
      have hsetD : (scatterData owner k owner.length e).set
          (start (bucketList owner owner.length) b0 + (bucketList owner e b0).length) e =
          scatterData owner k owner.length (e + 1) := by
        simp only [scatterData, ite_eq_right hcond, b0]
      have hsetC : (scatterCursors owner k owner.length e).set b0
          (start (bucketList owner owner.length) b0 + (bucketList owner e b0).length + 1) =
          scatterCursors owner k owner.length (e + 1) := by
        apply List.ext_getElem
        · simp [scatterCursors]
        · intro t h1 h2
          have ht : t < k := by simpa [scatterCursors] using h2
          by_cases htb : t = b0
          · subst htb
            rw [List.getElem_set_self]
            simp only [scatterCursors, List.getElem_map, List.getElem_range]
            rw [bucketList_succ, ite_eq_left (by wr_omega), List.length_append, List.length_singleton, Nat.add_assoc]
          · rw [List.getElem_set_ne (Ne.symm htb)]
            simp only [scatterCursors, List.getElem_map, List.getElem_range]
            rw [bucketList_succ, ite_eq_right (by wr_omega)]
      sep_step; try subst b
      sep_step; (try subst p_1); rw [hp_g]
      sep_step; rw [hsetD]
      sep_step
  · have hfin : scatterData owner k owner.length owner.length =
        targets k (bucketList owner owner.length) ++
        List.replicate (owner.length - start (bucketList owner owner.length) k) 0 :=
      scatterData_full_eq owner k owner.length howLe
    have hsp : Assn.list pData (scatterData owner k owner.length owner.length) =
        Assn.list pData (targets k (bucketList owner owner.length)) *
        Assn.free (pData + start (bucketList owner owner.length) k)
          (owner.length - start (bucketList owner owner.length) k) := by
      rw [hfin, Assn.list_append, targets_len]; rfl
    sep_apply hsp
    sep_step

@[expose] public section

/-- Three-pass linear-time counting sort partitioning `owner[0 .. m - 1]` into `k` CSR buckets. -/
wram_def bucketByOwner (cntP prefP scatP : ℕ) (owner, m, k, bOff, bCur, bData) {
  tmp := cntP(owner, m, bCur)
  tot := prefP(k, bCur, bOff)
  tmp := scatP(owner, m, bCur, bData)
  return tot
}

def bucketByOwnerSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (owner, k) args =>
    ⨆ (pOw : ℕ) (pOff : ℕ) (pCur : ℕ) (pData : ℕ),
      ⌜args = [pOw, owner.length, k, pOff, pCur, pData] ∧
        (∀ e < owner.length, owner.getD e 0 ≤ k) ∧
        pOw + owner.length < 2 ^ w ∧ pOff + k + 1 < 2 ^ w ∧
        pCur + k < 2 ^ w ∧ pData + owner.length < 2 ^ w⌝ *
      Assn.list pOw owner * Assn.free pOff (k + 1) * Assn.free pCur k * Assn.free pData owner.length
  post := fun (owner, k) args ret =>
    let f := bucketList owner owner.length
    ⨆ (pOw : ℕ) (pOff : ℕ) (pCur : ℕ) (pData : ℕ),
      ⌜args = [pOw, owner.length, k, pOff, pCur, pData] ∧ ret = start f k⌝ *
      Assn.list pOw owner * Assn.adj pOff pData k f *
      Assn.list pCur (scatterCursors owner k owner.length owner.length) *
      Assn.free (pData + start f k) (owner.length - start f k)

def bucketByOwnerCost (k m : ℕ) : ℕ :=
  countBucketsCost m + prefixSumBucketsCost k + scatterBucketsCost m + 60

end

public theorem bucketByOwner_meets {w : ℕ} {p : Program} {f cntP prefP scatP : ℕ}
    (hp : p.procs[f]? = some (bucketByOwner cntP prefP scatP))
    (hCnt : Meets w p cntP ((countBucketsSpec w).withCost fun x _ => countBucketsCost x.1.length))
    (hPref : Meets w p prefP ((prefixSumBucketsSpec w).withCost fun x _ => prefixSumBucketsCost x.2))
    (hScat : Meets w p scatP ((scatterBucketsSpec w).withCost fun x _ => scatterBucketsCost x.1.length)) :
    Meets w p f ((bucketByOwnerSpec w).withCost fun x _ => bucketByOwnerCost x.2 x.1.length) := by
  sep_enter ⟨owner, k⟩ with howLe hpOw hpOff hpCur hpData
  dsimp only [bucketByOwnerCost]
  sep_step from (owner, k)
  sep_step from (owner, k)
  try subst tot
  sep_step from (owner, k)
  have hadj : Assn.list pOff (offsets k (bucketList owner owner.length)) *
      Assn.list pData (targets k (bucketList owner owner.length)) =
      Assn.adj pOff pData k (bucketList owner owner.length) := rfl
  sep_apply hadj
  sep_step

end MinorDecomp.Wall
