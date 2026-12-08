module

public import MinorDecomp.Lean.TubrAlgoRadix
public import MinorDecomp.Lean.TubrAlgoTriv
public import MinorDecomp.Lean.TubrAlgoMultMath
import MinorDecomp.Wram.FastArithHook

/-!
# Grouping helpers for Korhonen, Lemmas 13.10 and 13.7

This file provides reusable deterministic Word-RAM primitives for canonical key construction,
key comparison, run scanning, and CSR emission used in Lemma 13.10 (`lem:algdecompmultihyperedges`)
and Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`):

* `canonicalKey X k nV`: sorted list of elements of a finset `X` (`|X| ≤ k`, elements `< nV`)
  padded with `nV` to length `k`; injective on such finsets.
* `tubrKeyEq`: compares two rows of a flat `m × k` key table in `O(k + 1)` time.
* `tubrMakeEdgeKey`: extracts `inc(e)` from an `HGState`, sorts it with `tubrInsSort`, and pads
  with `nV` to length `k`, in `O(k² + 1)` time.
* `tubrMultKeys`: builds the key table and eligible edge list for all edges `e < d` with
  `eSize[e] < k`, in `O((k² + 1) · d + 1)` time.
* `tubrScanRunEnd`: finds the end of a maximal equal-key run in a sorted index array, in
  `O((k + 1) · runLen + 1)` time.
* `tubrEmitRun`: copies `elig[ord[i .. lim - 1]]` into `edges[pos ..]`, in `O(lim - i + 1)` time.
* `tubrMultRuns`: scans all equal-key runs of length `≥ 3` and emits the first `runLen - 1` edges
  of each run into CSR `(off, edges)`, in `O((k + 1) · m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure canonical keys -/

/-- Canonical fixed-width key of length `k` for a finset `X` of vertices `< nV` with `|X| ≤ k`:
`X` sorted ascending, padded on the right with the sentinel `nV`. -/
def canonicalKey (X : Finset ℕ) (k nV : ℕ) : List ℕ :=
  X.sort (· ≤ ·) ++ List.replicate (k - X.card) nV

lemma canonicalKey_length {X : Finset ℕ} {k nV : ℕ} (hcard : X.card ≤ k) :
    (canonicalKey X k nV).length = k := by
  simp [canonicalKey, Finset.length_sort]; wr_omega

lemma canonicalKey_lt {X : Finset ℕ} {k nV : ℕ} (hlt : ∀ v ∈ X, v < nV) :
    ∀ x ∈ canonicalKey X k nV, x < nV + 1 := by
  intro x hx
  simp only [canonicalKey, List.mem_append, Finset.mem_sort, List.mem_replicate] at hx
  rcases hx with hX | ⟨_, rfl⟩
  · have := hlt x hX; wr_omega
  · wr_omega

lemma canonicalKey_filter_lt {X : Finset ℕ} {k nV : ℕ} (hlt : ∀ v ∈ X, v < nV) :
    (canonicalKey X k nV).filter (fun x => decide (x < nV)) = X.sort (· ≤ ·) := by
  unfold canonicalKey
  rw [List.filter_append]
  have h1 : (X.sort (· ≤ ·)).filter (fun x => decide (x < nV)) = X.sort (· ≤ ·) := by
    rw [List.filter_eq_self]
    intro x hx; simp [hlt x ((Finset.mem_sort _).mp hx)]
  have h2 : (List.replicate (k - X.card) nV).filter (fun x => decide (x < nV)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hxeq := (List.mem_replicate.mp hx).2
    subst hxeq; simp
  rw [h1, h2, List.append_nil]

/-- Two finsets of vertices `< nV` with `|X|, |Y| ≤ k` have the same canonical key iff they are equal. -/
lemma canonicalKey_eq_iff {X Y : Finset ℕ} {k nV : ℕ}
    (hX : ∀ v ∈ X, v < nV) (hY : ∀ v ∈ Y, v < nV) :
    canonicalKey X k nV = canonicalKey Y k nV ↔ X = Y := by
  constructor
  · intro heq
    have hf := congrArg (List.filter (fun x => decide (x < nV))) heq
    rw [canonicalKey_filter_lt hX, canonicalKey_filter_lt hY] at hf
    ext v
    have hm : v ∈ X.sort (· ≤ ·) ↔ v ∈ Y.sort (· ≤ ·) := by rw [hf]
    simpa [Finset.mem_sort] using hm
  · rintro rfl; rfl

/-- Two `≤`-sorted lists that are permutations of each other are equal. -/
private lemma sorted_eq_of_perm {l₁ l₂ : List ℕ} (h1 : l₁.Pairwise (· ≤ ·))
    (h2 : l₂.Pairwise (· ≤ ·)) (hp : l₁.Perm l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hp.symm).symm
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil _ _)
    | cons b bs =>
      have hab : a ≤ b := by
        have hb : b ∈ a :: as := hp.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp hb with rfl | h
        · exact le_refl _
        · exact List.rel_of_pairwise_cons h1 h
      have hba : b ≤ a := by
        have ha : a ∈ b :: bs := hp.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | h
        · exact le_refl _
        · exact List.rel_of_pairwise_cons h2 h
      have hEq : a = b := le_antisymm hab hba
      subst hEq
      congr 1
      exact ih (List.Pairwise.of_cons h1) (List.Pairwise.of_cons h2) (hp.cons_inv)

/-- Any nodup sorted list whose finset is `X` equals `X.sort (· ≤ ·)`. -/
lemma sorted_nodup_eq_finset_sort {l : List ℕ} {X : Finset ℕ}
    (hnd : l.Nodup) (hfs : l.toFinset = X)
    (hsorted : ∀ p q, p < q → q < l.length → l.getD p 0 ≤ l.getD q 0) :
    l = X.sort (· ≤ ·) := by
  have hperm : l.Perm (X.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd (X.sort_nodup _)]
    intro x; rw [Finset.mem_sort, ← hfs, List.mem_toFinset]
  have hpw : l.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := hsorted i j hij hj
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
  exact sorted_eq_of_perm hpw (X.pairwise_sort (· ≤ ·)) hperm

/-- Split a flat `Assn.list p xs` into three contiguous slices around `[lo, hi)`. -/
lemma assn_list_slice3 (p : ℕ) {xs : List ℕ} {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ xs.length) :
    Assn.list p xs =
      Assn.list p (xs.take lo) *
      Assn.list (p + lo) ((xs.drop lo).take (hi - lo)) *
      Assn.list (p + hi) (xs.drop hi) := by
  have h1 : xs = xs.take lo ++ ((xs.drop lo).take (hi - lo) ++ xs.drop hi) := by
    have hdrop : xs.drop lo = (xs.drop lo).take (hi - lo) ++ (xs.drop lo).drop (hi - lo) :=
      (List.take_append_drop (hi - lo) (xs.drop lo)).symm
    rw [List.drop_drop, show lo + (hi - lo) = hi by wr_omega] at hdrop
    rw [← hdrop, List.take_append_drop]
  conv_lhs => rw [h1]
  rw [Assn.list_append, Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega),
    List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega),
    Nat.add_assoc, show lo + (hi - lo) = hi by wr_omega]
  ac_rfl

/-- Reassemble a 3-slice update when a subslice `mid'` replaces `[lo, hi)` with the same length. -/
lemma keyVecAt_of_replace_slice {xs mid' : List ℕ} {k lo id : ℕ}
    (hlo : lo = id * k) (hmid : mid'.length = k) (hhi : lo + k ≤ xs.length) :
    keyVecAt (xs.take lo ++ mid' ++ xs.drop (lo + k)) k id = mid' := by
  unfold keyVecAt
  rw [← hlo, List.append_assoc, List.drop_append]
  have htk : (xs.take lo).length = lo := by rw [List.length_take]; wr_omega
  rw [htk, Nat.sub_self, List.drop_of_length_le (by wr_omega), List.nil_append, List.drop_zero,
    List.take_append_of_le_length (by wr_omega), List.take_of_length_le (le_of_eq hmid)]

lemma keyVecAt_of_replace_slice_ne {xs mid' : List ℕ} {k lo id id' : ℕ}
    (hlo : lo = id * k) (hmid : mid'.length = k) (hhi : lo + k ≤ xs.length) (hne : id' ≠ id) :
    keyVecAt (xs.take lo ++ mid' ++ xs.drop (lo + k)) k id' = keyVecAt xs k id' := by
  unfold keyVecAt
  by_cases hlt : id' < id
  · have hle : id' * k + k ≤ lo := by
      rw [hlo]
      have : (id' + 1) * k ≤ id * k := Nat.mul_le_mul_right k hlt
      rwa [Nat.add_mul, Nat.one_mul] at this
    rw [List.append_assoc, List.drop_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    rw [List.take_append_of_le_length (by rw [List.length_drop, List.length_take, Nat.min_eq_left (by wr_omega)]; wr_omega)]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega), List.take_drop]
  · have hgt : id + 1 ≤ id' := by wr_omega
    have hge : lo + k ≤ id' * k := by
      rw [hlo]
      have : (id + 1) * k ≤ id' * k := Nat.mul_le_mul_right k hgt
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hpref : (xs.take lo ++ mid').length = lo + k := by
      rw [List.length_append, List.length_take, Nat.min_eq_left (by wr_omega), hmid]
    have hpref_le : (xs.take lo ++ mid').length ≤ id' * k := by rw [hpref]; exact hge
    rw [List.drop_append, List.drop_of_length_le hpref_le, List.nil_append,
      hpref, List.drop_drop, show lo + k + (id' * k - (lo + k)) = id' * k by wr_omega]

/-! ## Procedure 1: `tubrKeyEq` -/

/-- Compare row `idx1` and row `idx2` (each of width `k`) in a flat key matrix `keysP`.
Returns `1` if the two key vectors are equal and `0` otherwise. -/
wram_def tubrKeyEq (keysP, idx1, idx2, k) {
  eq := 1
  c := 0
  while c < k {
    a := mem[keysP + (idx1 * k + c)]
    b := mem[keysP + (idx2 * k + c)]
    if a == b {
      eq := eq
    } else {
      eq := 0
    }
    c := c + 1
  }
  return eq
}

/-- Specification of `tubrKeyEq`. -/
def tubrKeyEqSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (keys, idx1, idx2, k) args => ⨆ keysP : ℕ,
    ⌜args = [keysP, idx1, idx2, k] ∧
      idx1 * k + k ≤ keys.length ∧ idx2 * k + k ≤ keys.length ∧
      keysP + keys.length < 2 ^ w ∧ k + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list keysP keys
  post := fun (keys, idx1, idx2, k) args r => ⨆ keysP : ℕ,
    ⌜args = [keysP, idx1, idx2, k] ∧
      r = if keyVecAt keys k idx1 = keyVecAt keys k idx2 then 1 else 0⌝ *
    Assn.list keysP keys

private structure KeyEqInv (keys : List ℕ) (idx1 idx2 k c eq : ℕ) : Prop where
  hc : c ≤ k
  heq : eq = if (keys.drop (idx1 * k)).take c = (keys.drop (idx2 * k)).take c then 1 else 0

theorem tubrKeyEq_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrKeyEq) :
    Meets w p f ((tubrKeyEqSpec w).withCost fun x _ => 45 * x.2.2.2 + 35) := by
  sep_enter ⟨keys, idx1, idx2, k⟩ with h1 h2 hkeysP hkW h1W
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[keysP, idx1, idx2, k, q.2.1, q.1, q.2.2.1, q.2.2.2],
      KeyEqInv keys idx1 idx2 k q.1 q.2.1,
      45 * (k - q.1) + 20,
      [Assn.list keysP keys]⟩ : SInv))
    (fun q => k - q.1)
    from (0, 1, 0, 0)
    with ⟨c, eq, aO, bO⟩
  · have hc_lt : c < k := hcond
    have hidx1_lt : idx1 * k + c < keys.length := by wr_omega
    have hidx2_lt : idx2 * k + c < keys.length := by wr_omega
    have htake1 : (keys.drop (idx1 * k)).take (c + 1) =
        (keys.drop (idx1 * k)).take c ++ [keys[idx1 * k + c]'hidx1_lt] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; wr_omega)]
      simp [List.getElem_drop]
    have htake2 : (keys.drop (idx2 * k)).take (c + 1) =
        (keys.drop (idx2 * k)).take c ++ [keys[idx2 * k + c]'hidx2_lt] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; wr_omega)]
      simp [List.getElem_drop]
    sep_step; try subst a
    sep_step; try subst b
    sep_step
    · sep_step; sep_step
      refine ⟨by wr_omega, ?_⟩
      rw [hinv.heq, htake1, htake2, hcond_1]
      by_cases hpre : (keys.drop (idx1 * k)).take c = (keys.drop (idx2 * k)).take c
      · simp [hpre]
      · simp [hpre]
    · sep_step; sep_step
      refine ⟨by wr_omega, ?_⟩
      rw [htake1, htake2]
      have hne : (keys.drop (idx1 * k)).take c ++ [keys[idx1 * k + c]'hidx1_lt] ≠
          (keys.drop (idx2 * k)).take c ++ [keys[idx2 * k + c]'hidx2_lt] := by
        intro heq
        have hlast := congrArg (fun l => l.getLast?) heq
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        exact hcond_1 hlast
      simp [hne]
  · have hc_eq : c = k := by have := hinv.hc; wr_omega
    subst hc_eq
    have hkey_final : eq = if keyVecAt keys c idx1 = keyVecAt keys c idx2 then 1 else 0 := by
      unfold keyVecAt; convert hinv.heq
    sep_run
  · exact ⟨Nat.zero_le _, by simp⟩

/-! ## Procedure 2: `tubrMakeEdgeKey` -/

/-- Read `inc(e)` from `HGState` into `rowP[0 .. len - 1]`, sort it with `insSortP`, and pad
`rowP[len .. k - 1]` with `nV`. -/
wram_def tubrMakeEdgeKey (insSortP : ℕ) (eIncHP, incVP, eiNextP, rowP, e, k, nV) {
  s := mem[eIncHP + e]
  len := 0
  while 0 < s {
    v := mem[incVP + s]
    mem[rowP + len] := v
    len := len + 1
    s := mem[eiNextP + s]
  }
  u := insSortP(rowP, len)
  while len < k {
    mem[rowP + len] := nV
    len := len + 1
  }
  return 0
}

/-- Input bundle for `tubrMakeEdgeKeySpec`. -/
structure MakeEdgeKeyIn where
  S : HGState
  row : List ℕ
  e : ℕ
  k : ℕ
  nV : ℕ

/-- Specification of `tubrMakeEdgeKey`. -/
def tubrMakeEdgeKeySpec (w : ℕ) : Spec MakeEdgeKeyIn where
  pre := fun I args => ⨆ (eihP : ℕ) (ivP : ℕ) (einP : ℕ) (rowP : ℕ),
    ⌜args = [eihP, ivP, einP, rowP, I.e, I.k, I.nV] ∧
      I.S.Valid ∧ I.e ∈ I.S.toHGraph.edges ∧
      (I.S.toHGraph.inc I.e).card ≤ I.k ∧
      (∀ v ∈ I.S.toHGraph.inc I.e, v < I.nV) ∧
      I.row.length = I.k ∧
      eihP + I.S.capE < 2 ^ w ∧ ivP + I.S.capI < 2 ^ w ∧ einP + I.S.capI < 2 ^ w ∧
      rowP + I.k < 2 ^ w ∧ I.nV + 1 < 2 ^ w ∧ I.k + 1 < 2 ^ w⌝ *
    Assn.list eihP I.S.eIncHead * Assn.list ivP I.S.incV *
    Assn.list einP I.S.eiNext * Assn.list rowP I.row
  post := fun I args r => ⨆ (eihP : ℕ) (ivP : ℕ) (einP : ℕ) (rowP : ℕ),
    ⌜args = [eihP, ivP, einP, rowP, I.e, I.k, I.nV] ∧ r = 0⌝ *
    Assn.list eihP I.S.eIncHead * Assn.list ivP I.S.incV *
    Assn.list einP I.S.eiNext * Assn.list rowP (canonicalKey (I.S.toHGraph.inc I.e) I.k I.nV)

private structure MakeKeyLoop1Inv (I : MakeEdgeKeyIn) (r : ℕ) (rowC : List ℕ) : Prop where
  hr : r ≤ (I.S.eSlots I.e).length
  len_row : rowC.length = I.k
  pref : rowC.take r = ((I.S.eSlots I.e).take r).map (fun s => I.S.incV.getD s 0)

private structure MakeKeyLoop2Inv (I : MakeEdgeKeyIn) (ys : List ℕ) (c : ℕ) (rowP2 : List ℕ) : Prop where
  hlo : (I.S.eSlots I.e).length ≤ c
  hhi : c ≤ I.k
  len : rowP2.length = I.k
  pref : rowP2.take c = ys ++ List.replicate (c - (I.S.eSlots I.e).length) I.nV

set_option maxHeartbeats 600000 in
theorem tubrMakeEdgeKey_meets {w : ℕ} {p : Program} {f insSortP : ℕ}
    (hp : p.procs[f]? = some (tubrMakeEdgeKey insSortP))
    (hIS : Meets w p insSortP ((tubrInsSortSpec w).withCost fun xs _ =>
      60 * xs.length * xs.length + 70 * xs.length + 40)) :
    Meets w p f ((tubrMakeEdgeKeySpec w).withCost fun I _ =>
      60 * I.k * I.k + 140 * I.k + 120) := by
  sep_enter I with hV he_mem hcard hlt_nV hrowL heih hiv hein hrowP hnV hkW
  have he_lt := (hV.mem_edges_iff.mp he_mem).1
  have he_cap := lt_of_lt_of_le he_lt hV.edgeNext_le
  have he_act := (hV.mem_edges_iff.mp he_mem).2
  have hSLL := (hV.eSLL I.e he_cap).1 he_act
  have hlen_eih := hV.len_eIncHead; have hlen_iv := hV.len_incV; have hlen_ein := hV.len_eiNext
  have hslots_len : (I.S.eSlots I.e).length = (I.S.toHGraph.inc I.e).card := by
    simp only [HGState.toHGraph]; rw [List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map]
  have hslots_le_k : (I.S.eSlots I.e).length ≤ I.k := hslots_len.symm ▸ hcard
  have he_eih : I.e < I.S.eIncHead.length := by wr_omega
  sep_step; try subst s
  have hs0 : I.S.eIncHead[I.e]'he_eih = (I.S.eSlots I.e).getD 0 0 := by
    rw [← List.getD_eq_getElem _ _ he_eih, hSLL.1.head_eq]
    cases hs : I.S.eSlots I.e <;> simp
  rw [hs0]
  sep_step
  -- Loop 1: read `inc(e)` into `row[0 .. len - 1]`.
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[eihP, ivP, einP, rowP, I.e, I.k, I.nV, (I.S.eSlots I.e).getD q.1 0, q.1, q.2.2.1, q.2.2.2],
      MakeKeyLoop1Inv I q.1 q.2.1,
      45 * ((I.S.eSlots I.e).length - q.1) + 60 * I.k * I.k + 95 * I.k + 90,
      [Assn.list eihP I.S.eIncHead, Assn.list ivP I.S.incV,
       Assn.list einP I.S.eiNext, Assn.list rowP q.2.1]⟩ : SInv))
    (fun q => (I.S.eSlots I.e).length - q.1)
    from (0, I.row, 0, 0)
    with ⟨r, rowC, vO, uO⟩
  · have hr_lt : r < (I.S.eSlots I.e).length := by
      by_contra hge
      have h0 : (I.S.eSlots I.e).getD r 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]; rfl
      wr_omega
    have hs_mem : (I.S.eSlots I.e).getD r 0 ∈ I.S.eSlots I.e := by
      rw [List.getD_eq_getElem _ _ hr_lt]; exact List.getElem_mem hr_lt
    have hs_b := hSLL.1.bounds _ hs_mem
    have hs_iv : (I.S.eSlots I.e).getD r 0 < I.S.incV.length := by
      have := hV.incNext_le; wr_omega
    have hs_ein : (I.S.eSlots I.e).getD r 0 < I.S.eiNext.length := by
      have := hV.incNext_le; wr_omega
    have hr_row : r < rowC.length := by rw [hinv.len_row]; wr_omega
    have hrowP' : rowP + rowC.length < 2 ^ w := by rw [hinv.len_row]; exact hrowP
    sep_step; try subst v
    have hv_g : I.S.incV[(I.S.eSlots I.e).getD r 0]'hs_iv = I.S.incV.getD ((I.S.eSlots I.e).getD r 0) 0 :=
      (List.getD_eq_getElem _ _ hs_iv).symm
    rw [hv_g]
    sep_step
    sep_step
    sep_step
    have hs_next : I.S.eiNext[(I.S.eSlots I.e).getD r 0]'hs_ein = (I.S.eSlots I.e).getD (r + 1) 0 := by
      rw [← List.getD_eq_getElem _ _ hs_ein]
      by_cases hlast : r + 1 < (I.S.eSlots I.e).length
      · have hst := hSLL.1.step r (by wr_omega)
        rwa [List.getD_eq_getElem _ _ hr_lt, List.getD_eq_getElem _ _ hlast]
      · have hne : I.S.eSlots I.e ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        have hl_eq : (I.S.eSlots I.e).getLast hne = (I.S.eSlots I.e).getD r 0 := by
          rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ hr_lt]; congr 1; wr_omega
        rw [← hl_eq, hSLL.1.last_zero hne, List.getD, List.getElem?_eq_none (by wr_omega)]; rfl
    rw [hs_next]
    refine ⟨by wr_omega, by rw [List.length_set, hinv.len_row], ?_⟩
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hr_row),
      List.take_set_of_le (le_refl r), hinv.pref, List.getElem_set_self,
      List.take_succ_eq_append_getElem hr_lt, List.map_append, List.map_singleton,
      List.getD_eq_getElem _ _ hr_lt]
  · -- Loop 1 exit: `r = (I.S.eSlots I.e).length`.
    have hr_eq : r = (I.S.eSlots I.e).length := by
      by_contra hne
      have hlt : r < (I.S.eSlots I.e).length := Nat.lt_of_le_of_ne hinv.hr hne
      have hs_mem : (I.S.eSlots I.e).getD r 0 ∈ I.S.eSlots I.e := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have := (hSLL.1.bounds _ hs_mem).1; wr_omega
    subst hr_eq
    have hrowC_len : rowC.length = I.k := hinv.len_row
    have hpref_eq : rowC.take (I.S.eSlots I.e).length = (I.S.eSlots I.e).map (fun s => I.S.incV.getD s 0) := by
      simpa [List.take_length] using hinv.pref
    -- Split `rowC` at `(I.S.eSlots I.e).length` to call `tubrInsSort`.
    have hsplit : Assn.list rowP rowC =
        Assn.list rowP (rowC.take (I.S.eSlots I.e).length) *
        Assn.list (rowP + (I.S.eSlots I.e).length) (rowC.drop (I.S.eSlots I.e).length) := by
      conv_lhs => rw [← List.take_append_drop (I.S.eSlots I.e).length rowC]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    sep_apply hsplit
    have htk_len : (rowC.take (I.S.eSlots I.e).length).length = (I.S.eSlots I.e).length := by
      rw [List.length_take, Nat.min_eq_left (by wr_omega)]
    have hrowP_tk : rowP + (rowC.take (I.S.eSlots I.e).length).length < 2 ^ w := by rw [htk_len]; wr_omega
    have h1W : 1 < 2 ^ w := by wr_omega
    have hmul_le : (I.S.eSlots I.e).length * (I.S.eSlots I.e).length ≤ I.k * I.k :=
      Nat.mul_le_mul hslots_le_k hslots_le_k
    sep_step from (rowC.take (I.S.eSlots I.e).length)
    have hys_len : ys.length = (rowC.take (I.S.eSlots I.e).length).length := h_2
    have hys_perm : ys.Perm (rowC.take (I.S.eSlots I.e).length) := h_3
    have hys_sort : ∀ p q, p < q → q < ys.length → ys.getD p 0 ≤ ys.getD q 0 := h_4
    have hys_eq : ys = (I.S.toHGraph.inc I.e).sort (· ≤ ·) := by
      apply sorted_nodup_eq_finset_sort
      · exact hys_perm.nodup_iff.mpr (hpref_eq ▸ hSLL.2.2.1)
      · ext x; simp only [List.mem_toFinset, hys_perm.mem_iff, hpref_eq, HGState.toHGraph]
      · exact hys_sort
    have hreasm : Assn.list rowP ys * Assn.list (rowP + (I.S.eSlots I.e).length) (rowC.drop (I.S.eSlots I.e).length) =
        Assn.list rowP (ys ++ rowC.drop (I.S.eSlots I.e).length) := by
      rw [Assn.list_append, hys_len, htk_len]
    sep_apply hreasm
    -- Loop 2: pad `row[len .. k - 1]` with `nV`.
    sep_while (fun (q : ℕ × List ℕ) =>
      (⟨[eihP, ivP, einP, rowP, I.e, I.k, I.nV, (I.S.eSlots I.e).getD (I.S.eSlots I.e).length 0,
         q.1, vO, 0],
        MakeKeyLoop2Inv I ys q.1 q.2,
        25 * (I.k - q.1) + 20,
        [Assn.list eihP I.S.eIncHead, Assn.list ivP I.S.incV,
         Assn.list einP I.S.eiNext, Assn.list rowP q.2]⟩ : SInv))
      (fun q => I.k - q.1)
      from ((I.S.eSlots I.e).length, ys ++ rowC.drop (I.S.eSlots I.e).length)
      with ⟨c, rowP2⟩
    · have hc_lt : c < I.k := hcond_1
      have hc_row : c < rowP2.length := by rw [hinv_1.len]; exact hc_lt
      have hrowP2 : rowP + rowP2.length < 2 ^ w := by rw [hinv_1.len]; exact hrowP
      sep_step; sep_step
      refine ⟨by have := hinv_1.hlo; wr_omega, by wr_omega, by rw [List.length_set, hinv_1.len], ?_⟩
      rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hc_row),
        List.take_set_of_le (le_refl c), hinv_1.pref, List.getElem_set_self,
        show c + 1 - (I.S.eSlots I.e).length = (c - (I.S.eSlots I.e).length) + 1 by have := hinv_1.hlo; wr_omega,
        List.replicate_succ', List.append_assoc]
    · have hc_eq : c = I.k := by have := hinv_1.hhi; wr_omega
      subst hc_eq
      have hrow_final : rowP2 = canonicalKey (I.S.toHGraph.inc I.e) I.k I.nV := by
        have h1 := hinv_1.pref
        rw [show rowP2.take I.k = rowP2 by rw [← hinv_1.len, List.take_length]] at h1
        rw [h1, hys_eq, hslots_len]; rfl
      rw [hrow_final]
      sep_run
    · have h60 : 60 * (rowC.take (I.S.eSlots I.e).length).length * (rowC.take (I.S.eSlots I.e).length).length ≤
          60 * I.k * I.k := by
        rw [htk_len]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 60 hslots_le_k) hslots_le_k
      have h60z : (↑(60 * (rowC.take (I.S.eSlots I.e).length).length * (rowC.take (I.S.eSlots I.e).length).length) : ℤ) ≤
          60 * ↑I.k * ↑I.k := by exact_mod_cast h60
      wr_omega
    · refine ⟨le_refl _, hslots_le_k, by rw [List.length_append, hys_len, htk_len, List.length_drop, hrowC_len]; wr_omega, ?_⟩
      rw [Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_append_of_le_length (by rw [hys_len, htk_len]),
        show ys.take (I.S.eSlots I.e).length = ys by rw [← htk_len, ← hys_len, List.take_length]]
  · exact ⟨Nat.zero_le _, hrowL, by simp⟩

/-! ## Procedure 3: `tubrMultKeys` -/

/-- Scan edges `e = 0 .. d - 1` of an `HGState`; for each edge with `eSize[e] < k`, append `e` to
`elig[m]` and write its canonical length-`k` key into row `m` of `keys`. Returns `m`. -/
wram_def tubrMultKeys (makeKeyP : ℕ) (eSizeP, eIncHP, incVP, eiNextP, d, k, nV, keysP, eligP) {
  m := 0
  e := 0
  while e < d {
    sz := mem[eSizeP + e]
    if sz < k {
      mem[eligP + m] := e
      rowP := keysP + m * k
      u := makeKeyP(eIncHP, incVP, eiNextP, rowP, e, k, nV)
      m := m + 1
    } else {
      m := m
    }
    e := e + 1
  }
  return m
}

/-- Input bundle for `tubrMultKeysSpec`. -/
structure MultKeysIn where
  S : HGState
  keys : List ℕ
  elig : List ℕ
  d : ℕ
  k : ℕ
  nV : ℕ

/-- Postcondition bundle for `tubrMultKeys`. -/
structure MultKeysPost (I : MultKeysIn) (m : ℕ) (keys' elig' : List ℕ) : Prop where
  hm : m ≤ I.d
  len_keys : keys'.length = I.keys.length
  len_elig : elig'.length = I.elig.length
  elig_eq : elig'.take m = (List.range I.d).filter (fun e => decide ((I.S.toHGraph.inc e).card < I.k))
  key_eq : ∀ id < m, keyVecAt keys' I.k id = canonicalKey (I.S.toHGraph.inc (elig'.getD id 0)) I.k I.nV
  key_lt : ∀ id < m, ∀ c < I.k, keys'.getD (id * I.k + c) 0 < I.nV + 1

/-- Specification of `tubrMultKeys`. -/
def tubrMultKeysSpec (w : ℕ) : Spec MultKeysIn where
  pre := fun I args => ⨆ (esP : ℕ) (eihP : ℕ) (ivP : ℕ) (einP : ℕ) (keysP : ℕ) (eligP : ℕ),
    ⌜args = [esP, eihP, ivP, einP, I.d, I.k, I.nV, keysP, eligP] ∧
      I.S.Valid ∧ I.S.toHGraph.edges = Finset.range I.d ∧
      (∀ e < I.d, ∀ v ∈ I.S.toHGraph.inc e, v < I.nV) ∧
      I.d * I.k ≤ I.keys.length ∧ I.d ≤ I.elig.length ∧
      esP + I.S.capE < 2 ^ w ∧ eihP + I.S.capE < 2 ^ w ∧
      ivP + I.S.capI < 2 ^ w ∧ einP + I.S.capI < 2 ^ w ∧
      keysP + I.keys.length < 2 ^ w ∧ eligP + I.elig.length < 2 ^ w ∧
      I.d + 1 < 2 ^ w ∧ I.k + 1 < 2 ^ w ∧ I.nV + 1 < 2 ^ w ∧ I.d * I.k + 1 < 2 ^ w⌝ *
    Assn.list esP I.S.eSize * Assn.list eihP I.S.eIncHead *
    Assn.list ivP I.S.incV * Assn.list einP I.S.eiNext *
    Assn.list keysP I.keys * Assn.list eligP I.elig
  post := fun I args m => ⨆ (esP : ℕ) (eihP : ℕ) (ivP : ℕ) (einP : ℕ) (keysP : ℕ) (eligP : ℕ)
      (keys' : List ℕ) (elig' : List ℕ),
    ⌜args = [esP, eihP, ivP, einP, I.d, I.k, I.nV, keysP, eligP] ∧
      MultKeysPost I m keys' elig'⌝ *
    Assn.list esP I.S.eSize * Assn.list eihP I.S.eIncHead *
    Assn.list ivP I.S.incV * Assn.list einP I.S.eiNext *
    Assn.list keysP keys' * Assn.list eligP elig'

private structure MultKeysInv (I : MultKeysIn) (e m : ℕ) (keysC eligC : List ℕ) : Prop where
  he : e ≤ I.d
  hm : m ≤ e
  len_keys : keysC.length = I.keys.length
  len_elig : eligC.length = I.elig.length
  elig_eq : eligC.take m = (List.range e).filter (fun x => decide ((I.S.toHGraph.inc x).card < I.k))
  key_eq : ∀ id < m, keyVecAt keysC I.k id = canonicalKey (I.S.toHGraph.inc (eligC.getD id 0)) I.k I.nV

set_option maxHeartbeats 600000 in
theorem tubrMultKeys_meets {w : ℕ} {p : Program} {f makeKeyP : ℕ}
    (hp : p.procs[f]? = some (tubrMultKeys makeKeyP))
    (hMK : Meets w p makeKeyP ((tubrMakeEdgeKeySpec w).withCost fun I _ =>
      60 * I.k * I.k + 140 * I.k + 120)) :
    Meets w p f ((tubrMultKeysSpec w).withCost fun I _ =>
      (60 * I.k * I.k + 140 * I.k + 180) * I.d + 60) := by
  sep_enter I with hV hedges hlt_nV hkeysL heligL hesP heihP hivP heinP hkeysP heligP hdW hkW hnW hdkW
  have hlen_es := hV.len_eSize
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[esP, eihP, ivP, einP, I.d, I.k, I.nV, keysP, eligP,
       q.2.1, q.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      MultKeysInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      (60 * I.k * I.k + 140 * I.k + 180) * (I.d - q.1) + 30,
      [Assn.list esP I.S.eSize, Assn.list eihP I.S.eIncHead,
       Assn.list ivP I.S.incV, Assn.list einP I.S.eiNext,
       Assn.list keysP q.2.2.1, Assn.list eligP q.2.2.2.1]⟩ : SInv))
    (fun q => I.d - q.1)
    from (0, 0, I.keys, I.elig, 0, 0, 0)
    with ⟨e, m, keysC, eligC, szO, rO, uO⟩
  · have he_lt : e < I.d := hcond
    have he_mem : e ∈ I.S.toHGraph.edges := by rw [hedges, Finset.mem_range]; exact he_lt
    have he_ltE := (hV.mem_edges_iff.mp he_mem).1
    have he_cap := lt_of_lt_of_le he_ltE hV.edgeNext_le
    have he_act := (hV.mem_edges_iff.mp he_mem).2
    have hSLL := (hV.eSLL e he_cap).1 he_act
    have he_es : e < I.S.eSize.length := by wr_omega
    have hsz_eq : I.S.eSize[e]'he_es = (I.S.toHGraph.inc e).card := by
      rw [← List.getD_eq_getElem _ _ he_es]
      simp only [HGState.toHGraph]
      rw [List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map, hSLL.2.1]
    sep_step; try subst sz
    rw [hsz_eq]
    sep_step
    · -- `(I.S.toHGraph.inc e).card < I.k`
      have hcard_lt : (I.S.toHGraph.inc e).card < I.k := hcond_1
      have hm_le_e : m ≤ e := hinv.hm
      have hm_lt : m < eligC.length := by rw [hinv.len_elig]; wr_omega
      have heligP' : eligP + eligC.length < 2 ^ w := by rw [hinv.len_elig]; exact heligP
      have hmk_le : (m + 1) * I.k ≤ keysC.length := by
        rw [hinv.len_keys]
        exact le_trans (Nat.mul_le_mul_right I.k (by wr_omega : m + 1 ≤ I.d)) hkeysL
      have hmk_eq : m * I.k + I.k = (m + 1) * I.k := by rw [Nat.add_mul, Nat.one_mul]
      have hmk_le_w : m * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
      have hmk_k_le_w : m * I.k + I.k ≤ I.d * I.k := hmk_eq ▸ Nat.mul_le_mul_right I.k (by wr_omega)
      sep_step -- elig[m] := e
      sep_step -- flatten seq
      sep_step -- flatten seq
      sep_step -- rowP := keysP + m * k
      sep_step -- flatten seq
      sep_apply (assn_list_slice3 keysP (lo := m * I.k) (hi := m * I.k + I.k)
        (Nat.le_add_right _ _) (hmk_eq ▸ hmk_le))
      have hmid_len : ((keysC.drop (m * I.k)).take (m * I.k + I.k - m * I.k)).length = I.k := by
        rw [Nat.add_sub_cancel_left, List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega)]
      have hrowP_w : keysP + m * I.k + I.k < 2 ^ w := by
        rw [hinv.len_keys] at hmk_le; wr_omega
      have hlt_e : ∀ v ∈ I.S.toHGraph.inc e, v < I.nV := hlt_nV e he_lt
      have hcard_le : (I.S.toHGraph.inc e).card ≤ I.k := Nat.le_of_lt hcard_lt
      sep_step from (MakeEdgeKeyIn.mk I.S ((keysC.drop (m * I.k)).take (m * I.k + I.k - m * I.k)) e I.k I.nV)
      wr_set keys' := keysC.take (m * I.k) ++ canonicalKey (I.S.toHGraph.inc e) I.k I.nV ++
        keysC.drop (m * I.k + I.k)
      have hck_len : (canonicalKey (I.S.toHGraph.inc e) I.k I.nV).length = I.k :=
        canonicalKey_length hcard_le
      have hreasm : Assn.list keysP (keysC.take (m * I.k)) *
          Assn.list (keysP + m * I.k) (canonicalKey (I.S.toHGraph.inc e) I.k I.nV) *
          Assn.list (keysP + (m * I.k + I.k)) (keysC.drop (m * I.k + I.k)) =
          Assn.list keysP keys' := by
        simp only [keys', Assn.list_append, List.length_append, List.length_take, hck_len,
          Nat.min_eq_left (by wr_omega : m * I.k ≤ keysC.length)]
      sep_apply hreasm
      sep_step; sep_step
      refine ⟨by wr_omega, by wr_omega, ?_, by rw [List.length_set, hinv.len_elig], ?_, ?_⟩
      · simp only [keys', List.length_append, List.length_take, List.length_drop, hck_len]
        have := hinv.len_keys; wr_omega
      · rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hm_lt),
          List.take_set_of_le (le_refl m), hinv.elig_eq, List.getElem_set_self,
          List.range_succ, List.filter_append, List.filter_cons,
          ite_eq_left (by simp [hcard_lt]), List.filter_nil]
      · intro id hid
        by_cases hidm : id = m
        · subst hidm
          rw [hg_getD_set_self hm_lt]
          exact keyVecAt_of_replace_slice rfl hck_len (hmk_eq ▸ hmk_le)
        · rw [hg_getD_set_ne (Ne.symm hidm),
            keyVecAt_of_replace_slice_ne rfl hck_len (hmk_eq ▸ hmk_le) hidm]
          exact hinv.key_eq id (by wr_omega)
    · -- `¬ (I.S.toHGraph.inc e).card < I.k`
      have hm_le_e : m ≤ e := hinv.hm
      sep_step; sep_step
      refine ⟨by wr_omega, by wr_omega, hinv.len_keys, hinv.len_elig, ?_, hinv.key_eq⟩
      rw [hinv.elig_eq, List.range_succ, List.filter_append, List.filter_cons,
        ite_eq_right (by simp [hcond_1]), List.filter_nil, List.append_nil]
  · have he_eq : e = I.d := by have := hinv.he; wr_omega
    subst he_eq
    sep_run
    refine ⟨hinv.hm, hinv.len_keys, hinv.len_elig, hinv.elig_eq, hinv.key_eq, ?_⟩
    intro id hid c hc
    have hkv := hinv.key_eq id hid
    have hcard_id : (I.S.toHGraph.inc (eligC.getD id 0)).card < I.k := by
      have hm_mem : eligC.getD id 0 ∈ eligC.take m := by
        rw [List.getD_eq_getElem _ _ (by rw [hinv.len_elig]; have := hinv.hm; wr_omega)]
        have : eligC[id]'(by rw [hinv.len_elig]; have := hinv.hm; wr_omega) =
            (eligC.take m)[id]'(by rw [List.length_take, hinv.len_elig]; have := hinv.hm; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      rw [hinv.elig_eq, List.mem_filter] at hm_mem
      exact of_decide_eq_true hm_mem.2
    have hid_lt_d : eligC.getD id 0 < I.d := by
      have hm_mem : eligC.getD id 0 ∈ eligC.take m := by
        rw [List.getD_eq_getElem _ _ (by rw [hinv.len_elig]; have := hinv.hm; wr_omega)]
        have : eligC[id]'(by rw [hinv.len_elig]; have := hinv.hm; wr_omega) =
            (eligC.take m)[id]'(by rw [List.length_take, hinv.len_elig]; have := hinv.hm; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      rw [hinv.elig_eq, List.mem_filter] at hm_mem
      exact List.mem_range.mp hm_mem.1
    have hkc_lt : id * I.k + c < keysC.length := by
      rw [hinv.len_keys]
      have : (id + 1) * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by have := hinv.hm; wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hmem_kv : keysC.getD (id * I.k + c) 0 ∈ keyVecAt keysC I.k id := by
      unfold keyVecAt
      have hc_l : c < ((keysC.drop (id * I.k)).take I.k).length := by
        rw [List.length_take, List.length_drop]; wr_omega
      have hget : ((keysC.drop (id * I.k)).take I.k)[c]'hc_l = keysC.getD (id * I.k + c) 0 := by
        rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ hkc_lt]
      rw [← hget]; exact List.getElem_mem hc_l
    rw [hkv] at hmem_kv
    exact canonicalKey_lt (hlt_nV _ hid_lt_d) _ hmem_kv
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl, by simp, fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-! ## Procedure 4a: `tubrScanRunEnd` -/

/-- Starting at index `i < m` in sorted array `ord`, return the smallest `j` (`i < j ≤ m`)
such that either `j = m` or `keyVec(ord[j]) ≠ keyVec(ord[i])`. -/
wram_def tubrScanRunEnd (keyEqP : ℕ) (keysP, ordP, m, k, i) {
  id0 := mem[ordP + i]
  j := i + 1
  same := 1
  while same == 1 {
    if j < m {
      idj := mem[ordP + j]
      same := keyEqP(keysP, id0, idj, k)
      if same == 1 {
        j := j + 1
      } else {
        same := 0
      }
    } else {
      same := 0
    }
  }
  return j
}

/-- Pure specification of the end of the equal-key run starting at `i`. -/
noncomputable def runEndAt (keys ord : List ℕ) (m k i : ℕ) : ℕ :=
  let key0 := keyVecAt keys k (ord.getD i 0)
  let rem := (List.range (m - (i + 1))).map (fun off => i + 1 + off)
  i + 1 + (rem.takeWhile (fun j => decide (keyVecAt keys k (ord.getD j 0) = key0))).length

lemma runEndAt_bounds {keys ord : List ℕ} {m k i : ℕ} (hi : i < m) :
    i < runEndAt keys ord m k i ∧ runEndAt keys ord m k i ≤ m := by
  unfold runEndAt
  wr_set pred : ℕ → Bool := fun j => decide (keyVecAt keys k (ord.getD j 0) = keyVecAt keys k (ord.getD i 0))
  have hle : (((List.range (m - (i + 1))).map (fun off => i + 1 + off)).takeWhile pred).length ≤
      ((List.range (m - (i + 1))).map (fun off => i + 1 + off)).length :=
    (List.takeWhile_prefix pred).sublist.length_le
  simp only [List.length_map, List.length_range] at hle
  change i < i + 1 + (((List.range (m - (i + 1))).map (fun off => i + 1 + off)).takeWhile pred).length ∧
    i + 1 + (((List.range (m - (i + 1))).map (fun off => i + 1 + off)).takeWhile pred).length ≤ m
  wr_omega

lemma runEndAt_eq_of_spec {keys ord : List ℕ} {m k i j : ℕ}
    (hij : i < j) (hjm : j ≤ m)
    (hall : ∀ p, i ≤ p → p < j → keyVecAt keys k (ord.getD p 0) = keyVecAt keys k (ord.getD i 0))
    (hstop : j < m → keyVecAt keys k (ord.getD j 0) ≠ keyVecAt keys k (ord.getD i 0)) :
    j = runEndAt keys ord m k i := by
  unfold runEndAt
  wr_set key0 := keyVecAt keys k (ord.getD i 0)
  wr_set rem := (List.range (m - (i + 1))).map (fun off => i + 1 + off)
  wr_set pred : ℕ → Bool := fun q => decide (keyVecAt keys k (ord.getD q 0) = key0)
  have hrem_len : rem.length = m - (i + 1) := by simp [rem]
  have hrem_get : ∀ off (hoff : off < rem.length), rem[off]'hoff = i + 1 + off := fun off hoff => by
    simp [rem]
  have htw_eq : rem.takeWhile pred = rem.take (j - (i + 1)) := by
    have h1 : rem = rem.take (j - (i + 1)) ++ rem.drop (j - (i + 1)) := (List.take_append_drop _ _).symm
    conv_lhs => rw [h1]
    have hall_tk : ∀ x ∈ rem.take (j - (i + 1)), pred x = true := by
      intro x hx
      obtain ⟨off, hoff, rfl⟩ := List.mem_iff_getElem.mp hx
      have hoff_lt : off < j - (i + 1) := by rw [List.length_take] at hoff; wr_omega
      have hoff_rem : off < rem.length := by wr_omega
      rw [List.getElem_take, hrem_get off hoff_rem]
      exact decide_eq_true (hall (i + 1 + off) (by wr_omega) (by wr_omega))
    rw [List.takeWhile_append_of_pos hall_tk]
    cases hdrop : rem.drop (j - (i + 1)) with
    | nil => simp
    | cons x xs =>
      have hne : j < m := by
        have hlen_d : (rem.drop (j - (i + 1))).length = m - j := by rw [List.length_drop, hrem_len]; wr_omega
        rw [hdrop] at hlen_d; simp at hlen_d; wr_omega
      have hx_eq : x = j := by
        have h0 : (rem.drop (j - (i + 1)))[0]'(by rw [hdrop]; simp) = x := by simp [hdrop]
        rw [List.getElem_drop, hrem_get (j - (i + 1) + 0) (by wr_omega)] at h0
        wr_omega
      have hfalse : pred x = false := by rw [hx_eq]; exact decide_eq_false (hstop hne)
      simp [hfalse]
  change j = i + 1 + (rem.takeWhile pred).length
  rw [htw_eq, List.length_take, hrem_len, Nat.min_eq_left (by wr_omega)]
  wr_omega

/-- Specification of `tubrScanRunEnd`. -/
def tubrScanRunEndSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (keys, ord, m, k, i) args => ⨆ (keysP : ℕ) (ordP : ℕ),
    ⌜args = [keysP, ordP, m, k, i] ∧
      i < m ∧ m * k ≤ keys.length ∧ ord.length = m ∧
      (∀ p < m, ord.getD p 0 < m) ∧
      keysP + keys.length < 2 ^ w ∧ ordP + m < 2 ^ w ∧
      m + 1 < 2 ^ w ∧ k + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list keysP keys * Assn.list ordP ord
  post := fun (keys, ord, m, k, i) args j => ⨆ (keysP : ℕ) (ordP : ℕ),
    ⌜args = [keysP, ordP, m, k, i] ∧
      j = runEndAt keys ord m k i ∧
      i < j ∧ j ≤ m ∧
      (∀ p, i ≤ p → p < j → keyVecAt keys k (ord.getD p 0) = keyVecAt keys k (ord.getD i 0)) ∧
      (j < m → keyVecAt keys k (ord.getD j 0) ≠ keyVecAt keys k (ord.getD i 0))⌝ *
    Assn.list keysP keys * Assn.list ordP ord

private structure ScanRunInv (keys ord : List ℕ) (m k i j same : ℕ) : Prop where
  hi : i < j
  hj : j ≤ runEndAt keys ord m k i
  hsame : same = 0 ∨ same = 1
  hall : ∀ p, i ≤ p → p < j → keyVecAt keys k (ord.getD p 0) = keyVecAt keys k (ord.getD i 0)
  hstop : same = 0 → j < m → keyVecAt keys k (ord.getD j 0) ≠ keyVecAt keys k (ord.getD i 0)

theorem tubrScanRunEnd_meets {w : ℕ} {p : Program} {f keyEqP : ℕ}
    (hp : p.procs[f]? = some (tubrScanRunEnd keyEqP))
    (hKE : Meets w p keyEqP ((tubrKeyEqSpec w).withCost fun x _ => 45 * x.2.2.2 + 35)) :
    Meets w p f ((tubrScanRunEndSpec w).withCost fun x _ =>
      (45 * x.2.2.2.1 + 75) * (runEndAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 - x.2.2.2.2) + 45) := by
  sep_enter ⟨keys, ord, m, k, i⟩ with hi hkeysL hordL hordLt hkeysP hordP hmW hkW h1W
  have hre_b := runEndAt_bounds (keys := keys) (ord := ord) (k := k) hi
  have hi_ord : i < ord.length := by wr_omega
  sep_step
  have hid0_g : ord[i]'hi_ord = ord.getD i 0 := (List.getD_eq_getElem _ _ hi_ord).symm
  rw [hid0_g]
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ) =>
    (⟨[keysP, ordP, m, k, i, ord.getD i 0, q.1, q.2.1, q.2.2],
      ScanRunInv keys ord m k i q.1 q.2.1,
      (45 * k + 75) * (runEndAt keys ord m k i - q.1) + (45 * k + 75) * q.2.1 + 20,
      [Assn.list keysP keys, Assn.list ordP ord]⟩ : SInv))
    (fun q => (runEndAt keys ord m k i - q.1) * 2 + q.2.1)
    from (i + 1, 1, 0)
    with ⟨j, same, idjO⟩
  · have hs1 : same = 1 := hcond
    subst hs1
    sep_step
    · have hj_lt : j < m := hcond_1
      have hj_ord : j < ord.length := by wr_omega
      sep_step
      have hidj_g : ord[j]'hj_ord = ord.getD j 0 := (List.getD_eq_getElem _ _ hj_ord).symm
      rw [hidj_g]
      have h1_le : ord.getD i 0 * k + k ≤ keys.length := by
        have hlt := hordLt i hi
        have : (ord.getD i 0 + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have h2_le : ord.getD j 0 * k + k ≤ keys.length := by
        have hlt := hordLt j hj_lt
        have : (ord.getD j 0 + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      sep_step from (keys, ord.getD i 0, ord.getD j 0, k)
      sep_step
      · have heq : keyVecAt keys k (ord.getD i 0) = keyVecAt keys k (ord.getD j 0) := by
          by_contra hne
          rw [hsame, ite_eq_right hne] at hcond_2
          wr_omega
        have hj_lt_re : j < runEndAt keys ord m k i := by
          by_contra hge
          have hj_eq : j = runEndAt keys ord m k i := by have := hinv.hj; wr_omega
          have hall' : ∀ p, i ≤ p → p < j + 1 → keyVecAt keys k (ord.getD p 0) = keyVecAt keys k (ord.getD i 0) := by
            intro p hpi hpj; by_cases hp : p = j; subst hp; exact heq.symm; exact hinv.hall p hpi (by wr_omega)
          unfold runEndAt at hj_eq
          wr_set key0 := keyVecAt keys k (ord.getD i 0)
          wr_set rem := (List.range (m - (i + 1))).map (fun off => i + 1 + off)
          wr_set pred : ℕ → Bool := fun q => decide (keyVecAt keys k (ord.getD q 0) = key0)
          have htw_ge : j + 1 - (i + 1) ≤ (rem.takeWhile pred).length := by
            have h1 : rem = rem.take (j + 1 - (i + 1)) ++ rem.drop (j + 1 - (i + 1)) :=
              (List.take_append_drop _ _).symm
            rw [h1, List.takeWhile_append_of_pos]
            · rw [List.length_append, List.length_take]
              simp only [rem, List.length_map, List.length_range]
              have := hinv.hi; wr_omega
            · intro x hx
              obtain ⟨off, hoff, rfl⟩ := List.mem_iff_getElem.mp hx
              have hoff_lt : off < j + 1 - (i + 1) := by rw [List.length_take] at hoff; wr_omega
              rw [List.getElem_take]; simp only [rem, List.getElem_map, List.getElem_range]
              exact decide_eq_true (hall' (i + 1 + off) (by wr_omega) (by wr_omega))
          have hjeq2 : j = i + 1 + (rem.takeWhile pred).length := hj_eq
          have := hinv.hi; wr_omega
        have hcred_sr : (45 * k + 75) * (runEndAt keys ord m k i - (j + 1)) + (45 * k + 75) =
            (45 * k + 75) * (runEndAt keys ord m k i - j) := by
          rw [← Nat.mul_succ, show (runEndAt keys ord m k i - (j + 1)).succ = runEndAt keys ord m k i - j by wr_omega]
        rw [hcond_2]
        sep_step
        refine ⟨by have := hinv.hi; wr_omega, by wr_omega, Or.inr rfl, ?_, fun h => by wr_omega⟩
        intro q hqi hqj
        by_cases hq : q = j
        · subst hq; exact heq.symm
        · exact hinv.hall q hqi (by wr_omega)
      · have hne : keyVecAt keys k (ord.getD j 0) ≠ keyVecAt keys k (ord.getD i 0) := by
          intro heq
          rw [hsame, ite_eq_left heq.symm] at hcond_2
          exact hcond_2 rfl
        sep_step
        exact ⟨hinv.hi, hinv.hj, Or.inl rfl, hinv.hall, fun _ _ => hne⟩
    · have hj_eq : j = m := by have := hinv.hj; wr_omega
      sep_step
      exact ⟨hinv.hi, hinv.hj, Or.inl rfl, hinv.hall, fun _ hlt => (by wr_omega)⟩
  · have hs0 : same = 0 := by rcases hinv.hsame with h | h; exact h; exact (hcond h).elim
    have hj_m : j ≤ m := le_trans hinv.hj hre_b.2
    have hj_re : j = runEndAt keys ord m k i := runEndAt_eq_of_spec hinv.hi hj_m hinv.hall (hinv.hstop hs0)
    have hhi := hinv.hi; have hall := hinv.hall; have hst := hinv.hstop hs0
    sep_run
  · refine ⟨Nat.lt_succ_self i, by wr_omega, Or.inr rfl, fun q hqi hqj => ?_, fun h => by wr_omega⟩
    have : q = i := by wr_omega
    subst this; rfl

/-! ## Procedure 4b: `tubrEmitRun` -/

/-- Copy `elig[ord[p]]` for `p = i .. lim - 1` into `edges[pos .. pos + (lim - i) - 1]`.
Returns `pos + (lim - i)`. -/
wram_def tubrEmitRun (eligP, ordP, edgesP, i, lim, pos) {
  p := i
  while p < lim {
    idp := mem[ordP + p]
    ep := mem[eligP + idp]
    mem[edgesP + pos] := ep
    pos := pos + 1
    p := p + 1
  }
  return pos
}

/-- Specification of `tubrEmitRun`. -/
def tubrEmitRunSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (elig, ord, edges, i, lim, pos) args => ⨆ (eligP : ℕ) (ordP : ℕ) (edgesP : ℕ),
    ⌜args = [eligP, ordP, edgesP, i, lim, pos] ∧
      i ≤ lim ∧ lim ≤ ord.length ∧
      (∀ p, i ≤ p → p < lim → ord.getD p 0 < elig.length) ∧
      pos + (lim - i) ≤ edges.length ∧
      eligP + elig.length < 2 ^ w ∧ ordP + ord.length < 2 ^ w ∧ edgesP + edges.length < 2 ^ w ∧
      lim + 1 < 2 ^ w ∧ pos + (lim - i) + 1 < 2 ^ w⌝ *
    Assn.list eligP elig * Assn.list ordP ord * Assn.list edgesP edges
  post := fun (elig, ord, edges, i, lim, pos) args pos' => ⨆ (eligP : ℕ) (ordP : ℕ) (edgesP : ℕ)
      (edges' : List ℕ),
    ⌜args = [eligP, ordP, edgesP, i, lim, pos] ∧
      pos' = pos + (lim - i) ∧
      edges'.length = edges.length ∧
      edges'.take pos = edges.take pos ∧
      (edges'.drop pos).take (lim - i) =
        ((ord.drop i).take (lim - i)).map (fun id => elig.getD id 0)⌝ *
    Assn.list eligP elig * Assn.list ordP ord * Assn.list edgesP edges'

private structure EmitRunInv (elig ord edges edgesC : List ℕ) (i lim pos cur : ℕ) : Prop where
  hi : i ≤ cur
  hlim : cur ≤ lim
  len : edgesC.length = edges.length
  pre : edgesC.take pos = edges.take pos
  sub : (edgesC.drop pos).take (cur - i) =
    ((ord.drop i).take (cur - i)).map (fun id => elig.getD id 0)

theorem tubrEmitRun_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrEmitRun) :
    Meets w p f ((tubrEmitRunSpec w).withCost fun x _ => 45 * (x.2.2.2.2.1 - x.2.2.2.1) + 30) := by
  sep_enter ⟨elig, ord, edges, i, lim, pos⟩ with hle hlim hordLt hposLe heligP hordP hedgesP hlimW hposW
  sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[eligP, ordP, edgesP, i, lim, pos + (q.1 - i), q.1, q.2.2.1, q.2.2.2],
      EmitRunInv elig ord edges q.2.1 i lim pos q.1,
      45 * (lim - q.1) + 20,
      [Assn.list eligP elig, Assn.list ordP ord, Assn.list edgesP q.2.1]⟩ : SInv))
    (fun q => lim - q.1)
    from (i, edges, 0, 0)
    with ⟨cur, edgesC, idpO, epO⟩
  · have hcur_lt : cur < lim := hcond
    have hhi_i := hinv.hi; have hlim_c := hinv.hlim; have hlen_c := hinv.len
    have hcur_ord : cur < ord.length := by wr_omega
    have hid_lt : ord.getD cur 0 < elig.length := hordLt cur hhi_i hcur_lt
    have hpos_lt : pos + (cur - i) < edgesC.length := by rw [hlen_c]; wr_omega
    have hedgesP' : edgesP + edgesC.length < 2 ^ w := by rw [hlen_c]; exact hedgesP
    sep_step
    have hid_g : ord[cur]'hcur_ord = ord.getD cur 0 := (List.getD_eq_getElem _ _ hcur_ord).symm
    rw [hid_g]
    sep_step; try subst ep
    have hep_g : elig[ord.getD cur 0]'hid_lt = elig.getD (ord.getD cur 0) 0 :=
      (List.getD_eq_getElem _ _ hid_lt).symm
    rw [hep_g]
    sep_step; sep_step; sep_step
    subst pos_1
    refine ⟨by wr_omega, by wr_omega, by rw [List.length_set, hlen_c], ?_, ?_⟩
    · rw [List.take_set_of_le (Nat.le_add_right pos (cur - i)), hinv.pre]
    · have hset_drop : (edgesC.set (pos + (cur - i)) (elig.getD (ord.getD cur 0) 0)).drop pos =
          (edgesC.drop pos).set (cur - i) (elig.getD (ord.getD cur 0) 0) := by
        rw [List.drop_set]; split_ifs with h
        · wr_omega
        · congr 1; wr_omega
      rw [hset_drop, show cur + 1 - i = (cur - i) + 1 by wr_omega,
        List.take_succ_eq_append_getElem (by rw [List.length_set, List.length_drop, hlen_c]; wr_omega),
        List.take_set_of_le (le_refl (cur - i)), hinv.sub, List.getElem_set_self,
        List.take_succ_eq_append_getElem (by rw [List.length_drop]; wr_omega),
        List.map_append, List.map_singleton]
      congr 2; rw [List.getElem_drop, List.getD_eq_getElem _ _ hcur_ord]
      congr 1; congr 1; wr_omega
  · have hcur_eq : cur = lim := by have := hinv.hlim; wr_omega
    subst hcur_eq
    have hlen := hinv.len; have hpre := hinv.pre; have hsub := hinv.sub
    sep_run
  · exact ⟨le_refl i, hle, rfl, rfl, by simp⟩

/-! ## Procedure 4: `tubrMultRuns` -/

/-- Scan sorted order `ord[0 .. m - 1]` into maximal equal-key runs; for each run of length
`runLen ≥ 3`, emit its first `runLen - 1` edges into CSR `(off, edges)`. Returns `numParts`. -/
wram_def tubrMultRuns (scanRunP emitRunP : ℕ) (keysP, eligP, ordP, m, k, offP, edgesP) {
  numParts := 0
  pos := 0
  mem[offP] := 0
  i := 0
  while i < m {
    j := scanRunP(keysP, ordP, m, k, i)
    runLen := j - i
    if 2 < runLen {
      lim := j - 1
      pos := emitRunP(eligP, ordP, edgesP, i, lim, pos)
      numParts := numParts + 1
      mem[offP + numParts] := pos
    } else {
      pos := pos
    }
    i := j
  }
  return numParts
}

/-- Input bundle for `tubrMultRunsSpec`. -/
structure MultRunsIn where
  H : HGraph ℕ ℕ
  keys : List ℕ
  elig : List ℕ
  ord : List ℕ
  off : List ℕ
  edges : List ℕ
  d : ℕ
  m : ℕ
  k : ℕ
  nV : ℕ

/-- Postcondition bundle for `tubrMultRuns`: gives the exact CSR invariants needed by
`mult_deg_ge_three` and `multSplitChain_correct`. -/
structure MultRunsPost (I : MultRunsIn) (numParts : ℕ) (off' edges' : List ℕ) : Prop where
  len_off : off'.length = I.off.length
  len_edges : edges'.length = I.edges.length
  numParts_le : numParts ≤ I.m
  pos_le : off'.getD numParts 0 ≤ I.m
  csr : ValidCSROff (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) numParts
  nd : (edges'.take (off'.getD numParts 0)).Nodup
  sub : ∀ e ∈ edges'.take (off'.getD numParts 0), e < I.d
  parts : ∀ i < numParts,
    2 ≤ (csrSlice (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) i).length ∧
    ∃ X : Finset ℕ, X.card < I.k ∧
      (∀ e ∈ csrSlice (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) i, I.H.inc e = X) ∧
      ∃ e' < I.d, e' ∉ edges'.take (off'.getD numParts 0) ∧ I.H.inc e' = X
  distinctX : ∀ i < numParts, ∀ j < numParts, i ≠ j →
    ∀ e₁ ∈ csrSlice (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) i,
    ∀ e₂ ∈ csrSlice (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) j,
      I.H.inc e₁ ≠ I.H.inc e₂
  mult_cover : ∀ Y : Finset ℕ,
    I.H.classCount Y ≤ 2 ∨
    ∃ i < numParts,
      (∀ e ∈ csrSlice (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) i, I.H.inc e = Y) ∧
      I.H.classCount Y ≤ (csrSlice (off'.take (numParts + 1)) (edges'.take (off'.getD numParts 0)) i).length + 1

/-- Specification of `tubrMultRuns`. -/
def tubrMultRunsSpec (w : ℕ) : Spec MultRunsIn where
  pre := fun I args => ⨆ (keysP : ℕ) (eligP : ℕ) (ordP : ℕ) (offP : ℕ) (edgesP : ℕ),
    ⌜args = [keysP, eligP, ordP, I.m, I.k, offP, edgesP] ∧
      I.H.edges = Finset.range I.d ∧
      (∀ e < I.d, ∀ v ∈ I.H.inc e, v < I.nV) ∧
      (∀ Y : Finset ℕ, I.k ≤ Y.card → I.H.classCount Y ≤ 1) ∧
      I.m ≤ I.d ∧ I.d * I.k ≤ I.keys.length ∧ I.d ≤ I.elig.length ∧
      I.ord.length = I.m ∧ I.m + 1 ≤ I.off.length ∧ I.m ≤ I.edges.length ∧
      I.elig.take I.m = (List.range I.d).filter (fun e => decide ((I.H.inc e).card < I.k)) ∧
      (∀ id < I.m, keyVecAt I.keys I.k id = canonicalKey (I.H.inc (I.elig.getD id 0)) I.k I.nV) ∧
      I.ord.Perm (List.range I.m) ∧
      (∀ p q, p < q → q < I.m →
        listLexLe (keyVecAt I.keys I.k (I.ord.getD p 0)) (keyVecAt I.keys I.k (I.ord.getD q 0))) ∧
      keysP + I.keys.length < 2 ^ w ∧ eligP + I.elig.length < 2 ^ w ∧
      ordP + I.m < 2 ^ w ∧ offP + I.off.length < 2 ^ w ∧ edgesP + I.edges.length < 2 ^ w ∧
      I.m + 1 < 2 ^ w ∧ I.k + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list keysP I.keys * Assn.list eligP I.elig * Assn.list ordP I.ord *
    Assn.list offP I.off * Assn.list edgesP I.edges
  post := fun I args numParts => ⨆ (keysP : ℕ) (eligP : ℕ) (ordP : ℕ) (offP : ℕ) (edgesP : ℕ)
      (off' : List ℕ) (edges' : List ℕ),
    ⌜args = [keysP, eligP, ordP, I.m, I.k, offP, edgesP] ∧
      MultRunsPost I numParts off' edges'⌝ *
    Assn.list keysP I.keys * Assn.list eligP I.elig * Assn.list ordP I.ord *
    Assn.list offP off' * Assn.list edgesP edges'

private structure MultRunsInv (I : MultRunsIn) (i numParts pos : ℕ)
    (offC edgesC : List ℕ) : Prop where
  hi : i ≤ I.m
  hnp : numParts ≤ i
  hpos : pos ≤ i
  len_off : offC.length = I.off.length
  len_edges : edgesC.length = I.edges.length
  off_zero : offC.getD 0 0 = 0
  off_end : offC.getD numParts 0 = pos
  off_mono : ∀ p < numParts, offC.getD p 0 ≤ offC.getD (p + 1) 0
  /-- Every emitted edge came from an index `< i` in `ord`, without duplicates. -/
  emit_sub : ∀ e ∈ edgesC.take pos,
    ∃ p < i, e = I.elig.getD (I.ord.getD p 0) 0
  emit_nd : (edgesC.take pos).Nodup
  /-- Boundary invariant: no key in `ord[0 .. i - 1]` appears in `ord[i .. m - 1]`. -/
  run_bd : ∀ p < i, ∀ q, i ≤ q → q < I.m →
    keyVecAt I.keys I.k (I.ord.getD p 0) ≠ keyVecAt I.keys I.k (I.ord.getD q 0)
  /-- Each emitted part `r < numParts` has size `≥ 2`, uniform incidence `X` (`|X| < k`),
  and a distinct kept witness index `p' < i` whose edge is NOT in `edgesC.take pos` (nor in any
  future emitted part since `p' < i`). -/
  parts : ∀ r < numParts,
    2 ≤ (csrSlice offC (edgesC.take pos) r).length ∧
    ∃ X : Finset ℕ, X.card < I.k ∧
      (∀ e ∈ csrSlice offC (edgesC.take pos) r, I.H.inc e = X) ∧
      ∃ p' < i, I.elig.getD (I.ord.getD p' 0) 0 ∉ edgesC.take pos ∧
        I.H.inc (I.elig.getD (I.ord.getD p' 0) 0) = X
  /-- Distinct parts have distinct incidence sets. -/
  distinctX : ∀ r₁ < numParts, ∀ r₂ < numParts, r₁ ≠ r₂ →
    ∀ e₁ ∈ csrSlice offC (edgesC.take pos) r₁,
    ∀ e₂ ∈ csrSlice offC (edgesC.take pos) r₂,
      I.H.inc e₁ ≠ I.H.inc e₂
  /-- Every position `p < i` whose class in `ord[0 .. i - 1]` has size `≥ 3` is covered by a part. -/
  covered : ∀ p < i,
    let Y := I.H.inc (I.elig.getD (I.ord.getD p 0) 0)
    ((Finset.range i).filter fun q => I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = Y).card ≤ 2 ∨
    ∃ r < numParts,
      (∀ e ∈ csrSlice offC (edgesC.take pos) r, I.H.inc e = Y) ∧
      ((Finset.range i).filter fun q => I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = Y).card ≤
        (csrSlice offC (edgesC.take pos) r).length + 1

set_option maxHeartbeats 800000 in
theorem tubrMultRuns_meets {w : ℕ} {p : Program} {f scanRunP emitRunP : ℕ}
    (hp : p.procs[f]? = some (tubrMultRuns scanRunP emitRunP))
    (hSR : Meets w p scanRunP ((tubrScanRunEndSpec w).withCost fun x _ =>
      (45 * x.2.2.2.1 + 75) * (runEndAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 - x.2.2.2.2) + 45))
    (hER : Meets w p emitRunP ((tubrEmitRunSpec w).withCost fun x _ =>
      45 * (x.2.2.2.2.1 - x.2.2.2.1) + 30)) :
    Meets w p f ((tubrMultRunsSpec w).withCost fun I _ =>
      (45 * I.k + 220) * I.m + 70) := by
  sep_enter I with hHedges hlt_nV hnoGeK hm_le hkeysL heligL hordL hoffL hedgesL
    heligEq hkeyEq hordPerm hordSort hkeysP heligP hordP hoffP hedgesP hmW hkW h1W
  have hordLt : ∀ q < I.m, I.ord.getD q 0 < I.m := fun q hq => by
    have hm : I.ord.getD q 0 ∈ I.ord := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    exact List.mem_range.mp (hordPerm.subset hm)
  have hordNodup : I.ord.Nodup := hordPerm.nodup_iff.mpr List.nodup_range
  have heligNodup : (I.elig.take I.m).Nodup := by
    rw [heligEq]; exact List.nodup_range.filter _
  have hmap_lt_d : ∀ q < I.m, I.elig.getD (I.ord.getD q 0) 0 < I.d ∧
      (I.H.inc (I.elig.getD (I.ord.getD q 0) 0)).card < I.k := by
    intro q hq
    have hid := hordLt q hq
    have hmem : I.elig.getD (I.ord.getD q 0) 0 ∈ I.elig.take I.m := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have : I.elig[I.ord.getD q 0]'(by wr_omega) =
          (I.elig.take I.m)[I.ord.getD q 0]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    rw [heligEq, List.mem_filter] at hmem
    exact ⟨List.mem_range.mp hmem.1, of_decide_eq_true hmem.2⟩
  have hmap_inj : ∀ p < I.m, ∀ q < I.m,
      I.elig.getD (I.ord.getD p 0) 0 = I.elig.getD (I.ord.getD q 0) 0 → p = q := by
    intro p hp q hq heq
    have hidp := hordLt p hp; have hidq := hordLt q hq
    have hp_e : I.ord.getD p 0 < I.elig.length := by wr_omega
    have hq_e : I.ord.getD q 0 < I.elig.length := by wr_omega
    have hp_tk : I.ord.getD p 0 < (I.elig.take I.m).length := by rw [List.length_take]; wr_omega
    have hq_tk : I.ord.getD q 0 < (I.elig.take I.m).length := by rw [List.length_take]; wr_omega
    have hgetp : (I.elig.take I.m)[(⟨I.ord.getD p 0, hp_tk⟩ : Fin _)] =
        (I.elig.take I.m)[(⟨I.ord.getD q 0, hq_tk⟩ : Fin _)] := by
      simp only [Fin.getElem_fin, List.getElem_take]
      rwa [← List.getD_eq_getElem _ 0 hp_e, ← List.getD_eq_getElem _ 0 hq_e]
    have hfin := List.nodup_iff_injective_getElem.mp heligNodup hgetp
    have hord_eq : I.ord.getD p 0 = I.ord.getD q 0 := congrArg Fin.val hfin
    have hp_o : p < I.ord.length := by wr_omega
    have hq_o : q < I.ord.length := by wr_omega
    have hget_ord : I.ord[(⟨p, hp_o⟩ : Fin _)] = I.ord[(⟨q, hq_o⟩ : Fin _)] := by
      simp only [Fin.getElem_fin]
      rwa [← List.getD_eq_getElem _ 0 hp_o, ← List.getD_eq_getElem _ 0 hq_o]
    exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hordNodup hget_ord)
  have hkey_iff_inc : ∀ p < I.m, ∀ q < I.m,
      keyVecAt I.keys I.k (I.ord.getD p 0) = keyVecAt I.keys I.k (I.ord.getD q 0) ↔
      I.H.inc (I.elig.getD (I.ord.getD p 0) 0) = I.H.inc (I.elig.getD (I.ord.getD q 0) 0) := by
    intro p hp q hq
    rw [hkeyEq _ (hordLt p hp), hkeyEq _ (hordLt q hq)]
    exact canonicalKey_eq_iff (hlt_nV _ (hmap_lt_d p hp).1) (hlt_nV _ (hmap_lt_d q hq).1)
  have hkeyLen : ∀ id ∈ I.ord, (keyVecAt I.keys I.k id).length = I.k := by
    intro id hid
    have hlt := List.mem_range.mp (hordPerm.subset hid)
    unfold keyVecAt
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    have : (id + 1) * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  have hkeysM : I.m * I.k ≤ I.keys.length := le_trans (Nat.mul_le_mul_right I.k hm_le) hkeysL
  have h0_off : 0 < I.off.length := by wr_omega
  sep_step; sep_step; sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[keysP, eligP, ordP, I.m, I.k, offP, edgesP,
       q.2.1, q.2.2.1, q.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      MultRunsInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      (45 * I.k + 220) * (I.m - q.1) + 30,
      [Assn.list keysP I.keys, Assn.list eligP I.elig, Assn.list ordP I.ord,
       Assn.list offP q.2.2.2.1, Assn.list edgesP q.2.2.2.2.1]⟩ : SInv))
    (fun q => I.m - q.1)
    from (0, 0, 0, I.off.set 0 0, I.edges, 0, 0, 0)
    with ⟨i, np, pos, offC, edgesC, jO, rlO, limO⟩
  · have hi_lt : i < I.m := hcond
    sep_step from (I.keys, I.ord, I.m, I.k, i)
    subst j
    wr_set j := runEndAt I.keys I.ord I.m I.k i
    have hj_gt : i < j := h_1
    have hj_le : j ≤ I.m := h_2
    have hj_all : ∀ p, i ≤ p → p < j →
        keyVecAt I.keys I.k (I.ord.getD p 0) = keyVecAt I.keys I.k (I.ord.getD i 0) := h_3
    have hj_stop : j < I.m →
        keyVecAt I.keys I.k (I.ord.getD j 0) ≠ keyVecAt I.keys I.k (I.ord.getD i 0) := h_4
    -- Boundary invariant holds at `j`!
    have hrun_bd_j : ∀ p < j, ∀ q, j ≤ q → q < I.m →
        keyVecAt I.keys I.k (I.ord.getD p 0) ≠ keyVecAt I.keys I.k (I.ord.getD q 0) := by
      intro p hp q hqj hqm heq
      by_cases hpi : p < i
      · exact hinv.run_bd p hpi q (by wr_omega) hqm heq
      · have hpi_eq := hj_all p (by wr_omega) hp
        have hjl : j < I.m := by wr_omega
        have hmid := keyVec_eq_between hkeyLen (fun a b hab hb => hordSort a b hab (by wr_omega))
          (le_of_lt hj_gt) hqj (by wr_omega) (hpi_eq.symm.trans heq)
        exact hj_stop hjl hmid
    -- Every `q < j` with same `inc` as `i` satisfies `i ≤ q < j`!
    have hrun_filter : ((Finset.range j).filter fun q =>
        I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = I.H.inc (I.elig.getD (I.ord.getD i 0) 0)) =
        Finset.Ico i j := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hqj, hinc⟩
        refine ⟨?_, hqj⟩
        by_contra hqi
        have hkeq := (hkey_iff_inc q (by wr_omega) i hi_lt).mpr hinc
        exact hinv.run_bd q (by wr_omega) i (le_refl i) hi_lt hkeq
      · rintro ⟨hqi, hqj⟩
        exact ⟨hqj, (hkey_iff_inc q (by wr_omega) i hi_lt).mp (hj_all q hqi hqj)⟩
    have hrun_card : ((Finset.range j).filter fun q =>
        I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = I.H.inc (I.elig.getD (I.ord.getD i 0) 0)).card = j - i := by
      rw [hrun_filter, Nat.card_Ico]
    -- Every `p < i` has the exact same class inside `range j` as inside `range i`!
    have hprev_filter : ∀ p < i,
        ((Finset.range j).filter fun q =>
          I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = I.H.inc (I.elig.getD (I.ord.getD p 0) 0)) =
        ((Finset.range i).filter fun q =>
          I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = I.H.inc (I.elig.getD (I.ord.getD p 0) 0)) := by
      intro p hp
      ext q; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqj, hinc⟩
        refine ⟨?_, hinc⟩
        by_contra hqi
        have hkeq := (hkey_iff_inc p (by wr_omega) q (by wr_omega)).mpr hinc.symm
        exact hinv.run_bd p hp q (by wr_omega) (by wr_omega) hkeq
      · rintro ⟨hqi, hinc⟩; exact ⟨by wr_omega, hinc⟩
    sep_step -- runLen := j - i
    sep_step
    · -- Branch `3 ≤ j - i`: emit `[i, j - 1)` as a new part!
      have hrl3 : 3 ≤ j - i := by wr_omega
      have hlim_ge : i ≤ j - 1 := by wr_omega
      have hlim_le : j - 1 ≤ I.ord.length := by wr_omega
      have hordLt_sub : ∀ p, i ≤ p → p < j - 1 → I.ord.getD p 0 < I.elig.length := fun p _ hp => by
        have := hordLt p (by wr_omega); wr_omega
      have hpos_add : pos + (j - 1 - i) ≤ edgesC.length := by
        rw [hinv.len_edges]; have := hinv.hpos; wr_omega
      have hedgesP' : edgesP + edgesC.length < 2 ^ w := by rw [hinv.len_edges]; exact hedgesP
      have hpos_addW : pos + (j - 1 - i) + 1 < 2 ^ w := by have := hinv.hpos; wr_omega
      have hlimW : j - 1 + 1 < 2 ^ w := by wr_omega
      sep_step -- flatten seq
      sep_step -- lim := j - 1
      sep_step -- flatten seq
      sep_step from (I.elig, I.ord, edgesC, i, j - 1, pos)
      have hpos'_eq : pos_1 = pos + (j - 1 - i) := hpos_1
      have hedges'_len : edges'.length = edgesC.length := h_5
      have hedges'_pre : edges'.take pos = edgesC.take pos := h_6
      have hedges'_new : (edges'.drop pos).take (j - 1 - i) =
          ((I.ord.drop i).take (j - 1 - i)).map (fun id => I.elig.getD id 0) := h_7
      have hnp_lt : np + 1 < offC.length := by rw [hinv.len_off]; have := hinv.hnp; wr_omega
      have hoffP' : offP + offC.length < 2 ^ w := by rw [hinv.len_off]; exact hoffP
      sep_step -- numParts := numParts + 1
      sep_step -- mem[offP + numParts] := pos_1
      have hcost_emit : (45 * I.k + 75) * (j - i) + 45 + (45 * (j - 1 - i) + 30) +
          ((45 * I.k + 220) * (I.m - j) + 30) + 60 ≤ (45 * I.k + 220) * (I.m - i) + 30 := by
        have h1 : (45 * I.k + 220) * (I.m - i) = (45 * I.k + 220) * (j - i) + (45 * I.k + 220) * (I.m - j) := by
          rw [← Nat.mul_add, show (j - i) + (I.m - j) = I.m - i by wr_omega]
        have h2 : (45 * I.k + 220) * (j - i) = (45 * I.k + 75) * (j - i) + 145 * (j - i) := by
          rw [← Nat.add_mul]
        wr_omega
      sep_step -- flatten seq
      sep_step -- i := j
      -- Key facts about the updated prefix `edges'.take pos_1`:
      have hpos_le' : pos ≤ pos_1 := by wr_omega
      have htake_split : edges'.take pos_1 =
          edgesC.take pos ++ ((I.ord.drop i).take (j - 1 - i)).map (fun id => I.elig.getD id 0) := by
        rw [hpos'_eq, List.take_add, hedges'_pre, hedges'_new]
      have hnew_mem : ∀ e ∈ ((I.ord.drop i).take (j - 1 - i)).map (fun id => I.elig.getD id 0),
          ∃ p, i ≤ p ∧ p < j - 1 ∧ e = I.elig.getD (I.ord.getD p 0) 0 := by
        intro e he
        obtain ⟨id, hid, rfl⟩ := List.mem_map.mp he
        obtain ⟨off, hoff, hid_eq⟩ := List.mem_iff_getElem.mp hid
        have hoff_lt : off < j - 1 - i := by rw [List.length_take] at hoff; wr_omega
        rw [List.getElem_take, List.getElem_drop] at hid_eq
        refine ⟨i + off, by wr_omega, by wr_omega, ?_⟩
        rw [List.getD_eq_getElem I.ord 0 (by wr_omega), hid_eq]
      have hnew_nd : (((I.ord.drop i).take (j - 1 - i)).map (fun id => I.elig.getD id 0)).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have ha : a.1 < j - 1 - i := by have := a.2; simp [List.length_take, List.length_drop] at this; wr_omega
        have hb : b.1 < j - 1 - i := by have := b.2; simp [List.length_take, List.length_drop] at this; wr_omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop] at hab
        have heq_e : I.elig.getD (I.ord.getD (i + a.1) 0) 0 = I.elig.getD (I.ord.getD (i + b.1) 0) 0 := by
          rw [List.getD_eq_getElem I.ord 0 (by wr_omega), List.getD_eq_getElem I.ord 0 (by wr_omega)]
          exact hab
        have := hmap_inj (i + a.1) (by wr_omega) (i + b.1) (by wr_omega) heq_e
        exact Fin.ext (by wr_omega)
      have hnew_disj : ∀ e ∈ edgesC.take pos,
          e ∉ ((I.ord.drop i).take (j - 1 - i)).map (fun id => I.elig.getD id 0) := by
        intro e he1 he2
        obtain ⟨p1, hp1, rfl⟩ := hinv.emit_sub e he1
        obtain ⟨p2, hp2i, hp2j, heq⟩ := hnew_mem _ he2
        have := hmap_inj p1 (by wr_omega) p2 (by wr_omega) heq
        wr_omega
      have hoff_mono' : ∀ p < np + 1, (offC.set (np + 1) pos_1).getD p 0 ≤
          (offC.set (np + 1) pos_1).getD (p + 1) 0 := by
        intro p hp
        by_cases hpn : p = np
        · subst hpn
          rw [hg_getD_set_ne (by wr_omega), hg_getD_set_self hnp_lt, hinv.off_end]; wr_omega
        · rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
          exact hinv.off_mono p (by wr_omega)
      have hoff_le_pos : ∀ r ≤ np, offC.getD r 0 ≤ pos := by
        intro r hr
        have hstep : ∀ b, b ≤ np → ∀ a ≤ b, offC.getD a 0 ≤ offC.getD b 0 := by
          intro b
          induction b with
          | zero => intro _ a ha; have h0 : a = 0 := Nat.le_zero.mp ha; subst h0; exact le_refl _
          | succ b ih =>
            intro hb a ha
            rcases eq_or_lt_of_le ha with rfl | hlt
            · exact le_refl _
            · exact le_trans (ih (by wr_omega) a (by wr_omega)) (hinv.off_mono b (by wr_omega))
        exact (hstep np (le_refl np) r hr).trans (le_of_eq hinv.off_end)
      have hslice_old : ∀ r < np,
          csrSlice (offC.set (np + 1) pos_1) (edges'.take pos_1) r = csrSlice offC (edgesC.take pos) r := by
        intro r hr
        unfold csrSlice
        rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
        have hhi_r : offC.getD (r + 1) 0 ≤ pos := hoff_le_pos (r + 1) (by wr_omega)
        have htake_eq : (edges'.take pos_1).take pos = edgesC.take pos := by
          rw [List.take_take, Nat.min_eq_left hpos_le', hedges'_pre]
        have h1 : (((edges'.take pos_1).take pos).drop (offC.getD r 0)).take
              (offC.getD (r + 1) 0 - offC.getD r 0) =
            ((edges'.take pos_1).drop (offC.getD r 0)).take
              (offC.getD (r + 1) 0 - offC.getD r 0) := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
        rw [← htake_eq, h1]
      have hslice_new : csrSlice (offC.set (np + 1) pos_1) (edges'.take pos_1) np =
          ((I.ord.drop i).take (j - 1 - i)).map (fun id => I.elig.getD id 0) := by
        unfold csrSlice
        rw [hg_getD_set_self hnp_lt, hg_getD_set_ne (by wr_omega), hinv.off_end, htake_split]
        have hlen_pre : (edgesC.take pos).length = pos := by
          rw [List.length_take, hinv.len_edges]; have := hinv.hpos; wr_omega
        rw [List.drop_append, List.drop_of_length_le (le_of_eq hlen_pre), List.nil_append,
          hlen_pre, Nat.sub_self, List.drop_zero,
          List.take_of_length_le (by simp [List.length_take, List.length_drop]; wr_omega)]
      refine ⟨hj_le, by have := hinv.hnp; wr_omega, by have := hinv.hpos; wr_omega,
        by rw [List.length_set, hinv.len_off], hedges'_len.trans hinv.len_edges,
        by rw [hg_getD_set_ne (by wr_omega), hinv.off_zero],
        by rw [hg_getD_set_self hnp_lt], hoff_mono', ?_, ?_, hrun_bd_j, ?_, ?_, ?_⟩
      · intro e he
        rw [htake_split, List.mem_append] at he
        rcases he with h1 | h2
        · obtain ⟨p, hp, rfl⟩ := hinv.emit_sub e h1; exact ⟨p, by wr_omega, rfl⟩
        · obtain ⟨p, _, hpj, rfl⟩ := hnew_mem e h2; exact ⟨p, by wr_omega, rfl⟩
      · rw [htake_split, List.nodup_append]
        exact ⟨hinv.emit_nd, hnew_nd, fun a ha b hb heq => hnew_disj a ha (heq ▸ hb)⟩
      · intro r hr
        by_cases hrn : r = np
        · subst hrn; rw [hslice_new]
          refine ⟨by simp [List.length_take, List.length_drop]; wr_omega,
            I.H.inc (I.elig.getD (I.ord.getD i 0) 0), (hmap_lt_d i hi_lt).2, ?_,
            j - 1, by wr_omega, ?_, ?_⟩
          · intro e he
            obtain ⟨p, hpi, hpj, rfl⟩ := hnew_mem e he
            exact (hkey_iff_inc p (by wr_omega) i hi_lt).mp (hj_all p hpi (by wr_omega))
          · intro hmem
            rw [htake_split, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · obtain ⟨p, hp, heq⟩ := hinv.emit_sub _ h1
              have := hmap_inj (j - 1) (by wr_omega) p (by wr_omega) heq; wr_omega
            · obtain ⟨p, _, hpj, heq⟩ := hnew_mem _ h2
              have := hmap_inj (j - 1) (by wr_omega) p (by wr_omega) heq; wr_omega
          · exact (hkey_iff_inc (j - 1) (by wr_omega) i hi_lt).mp (hj_all (j - 1) (by wr_omega) (by wr_omega))
        · rw [hslice_old r (by wr_omega)]
          obtain ⟨hge2, X, hXk, hXall, p', hp'i, hp'not, hp'X⟩ := hinv.parts r (by wr_omega)
          refine ⟨hge2, X, hXk, hXall, p', by wr_omega, ?_, hp'X⟩
          intro hmem
          rw [htake_split, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · exact hp'not h1
          · obtain ⟨p, hpi, _, heq⟩ := hnew_mem _ h2
            have := hmap_inj p' (by wr_omega) p (by wr_omega) heq; wr_omega
      · intro r₁ hr₁ r₂ hr₂ hne e₁ he₁ e₂ he₂
        by_cases h1 : r₁ = np <;> by_cases h2 : r₂ = np
        · exact (hne (h1.trans h2.symm)).elim
        · subst h1; rw [hslice_new] at he₁; rw [hslice_old r₂ (by wr_omega)] at he₂
          obtain ⟨p₁, hp₁i, hp₁j, rfl⟩ := hnew_mem e₁ he₁
          have he₂_mem : e₂ ∈ edgesC.take pos := csrSlice_mem_edges he₂
          obtain ⟨p₂, hp₂i, rfl⟩ := hinv.emit_sub e₂ he₂_mem
          intro hinc
          exact hinv.run_bd p₂ hp₂i p₁ hp₁i (by wr_omega) ((hkey_iff_inc p₂ (by wr_omega) p₁ (by wr_omega)).mpr hinc.symm)
        · subst h2; rw [hslice_old r₁ (by wr_omega)] at he₁; rw [hslice_new] at he₂
          have he₁_mem : e₁ ∈ edgesC.take pos := csrSlice_mem_edges he₁
          obtain ⟨p₁, hp₁i, rfl⟩ := hinv.emit_sub e₁ he₁_mem
          obtain ⟨p₂, hp₂i, hp₂j, rfl⟩ := hnew_mem e₂ he₂
          intro hinc
          exact hinv.run_bd p₁ hp₁i p₂ hp₂i (by wr_omega) ((hkey_iff_inc p₁ (by wr_omega) p₂ (by wr_omega)).mpr hinc)
        · rw [hslice_old r₁ (by wr_omega)] at he₁; rw [hslice_old r₂ (by wr_omega)] at he₂
          exact hinv.distinctX r₁ (by wr_omega) r₂ (by wr_omega) hne e₁ he₁ e₂ he₂
      · intro p hp
        by_cases hpi : p < i
        · dsimp only
          rw [hprev_filter p hpi]
          rcases hinv.covered p hpi with hle2 | ⟨r, hr, hall, hcard⟩
          · exact Or.inl hle2
          · right; refine ⟨r, by wr_omega, ?_, ?_⟩
            · rw [hslice_old r hr]; exact hall
            · rw [hslice_old r hr]; exact hcard
        · dsimp only
          have hinc_pi : I.H.inc (I.elig.getD (I.ord.getD p 0) 0) = I.H.inc (I.elig.getD (I.ord.getD i 0) 0) :=
            (hkey_iff_inc p (by wr_omega) i hi_lt).mp (hj_all p (by wr_omega) hp)
          rw [hinc_pi, hrun_card]
          right; refine ⟨np, Nat.lt_succ_self np, ?_, ?_⟩
          · rw [hslice_new]; intro e he
            obtain ⟨q, hqi, hqj, rfl⟩ := hnew_mem e he
            exact (hkey_iff_inc q (by wr_omega) i hi_lt).mp (hj_all q hqi (by wr_omega))
          · rw [hslice_new]; simp [List.length_take, List.length_drop]; wr_omega
    · -- Branch `j - i < 3`: skip run!
      have hrl_lt3 : j - i < 3 := by wr_omega
      have hcost_skip : (45 * I.k + 75) * (j - i) + 45 + ((45 * I.k + 220) * (I.m - j) + 30) + 50 ≤
          (45 * I.k + 220) * (I.m - i) + 30 := by
        have h1 : (45 * I.k + 220) * (I.m - i) = (45 * I.k + 220) * (j - i) + (45 * I.k + 220) * (I.m - j) := by
          rw [← Nat.mul_add, show (j - i) + (I.m - j) = I.m - i by wr_omega]
        have h2 : (45 * I.k + 220) * (j - i) = (45 * I.k + 75) * (j - i) + 145 * (j - i) := by
          rw [← Nat.add_mul]
        wr_omega
      sep_step; sep_step
      · refine ⟨hj_le, by have := hinv.hnp; wr_omega, by have := hinv.hpos; wr_omega,
          hinv.len_off, hinv.len_edges, hinv.off_zero, hinv.off_end, hinv.off_mono,
          fun e he => by obtain ⟨p, hp, rfl⟩ := hinv.emit_sub e he; exact ⟨p, by wr_omega, rfl⟩,
          hinv.emit_nd, hrun_bd_j,
          fun r hr => by
            obtain ⟨hge2, X, hXk, hXall, p', hp'i, hp'not, hp'X⟩ := hinv.parts r hr
            exact ⟨hge2, X, hXk, hXall, p', by wr_omega, hp'not, hp'X⟩,
          hinv.distinctX, fun p hp => ?_⟩
        by_cases hpi : p < i
        · dsimp only; rw [hprev_filter p hpi]; exact hinv.covered p hpi
        · dsimp only
          have hinc_pi : I.H.inc (I.elig.getD (I.ord.getD p 0) 0) = I.H.inc (I.elig.getD (I.ord.getD i 0) 0) :=
            (hkey_iff_inc p (by wr_omega) i hi_lt).mp (hj_all p (by wr_omega) hp)
          rw [hinc_pi, hrun_card]
          exact Or.inl (by wr_omega)
  · -- Loop exit (`i = I.m`): prove `MultRunsPost`!
    have hi_eq : i = I.m := by have := hinv.hi; wr_omega
    subst hi_eq
    have hpos_le : pos ≤ I.m := hinv.hpos
    have hnp_le : np ≤ I.m := hinv.hnp
    have hpos_le_e : pos ≤ I.edges.length := le_trans hpos_le hedgesL
    have hnp1_le : np + 1 ≤ offC.length := by rw [hinv.len_off]; wr_omega
    have htake_getD : ∀ r < np + 1, (offC.take (np + 1)).getD r 0 = offC.getD r 0 := fun r hr => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega), List.getElem_take,
        List.getD_eq_getElem _ _ (by wr_omega)]
    have hslice_take : ∀ r < np, csrSlice (offC.take (np + 1)) (edgesC.take pos) r =
        csrSlice offC (edgesC.take pos) r := fun r hr => by
      unfold csrSlice; rw [htake_getD r (by wr_omega), htake_getD (r + 1) (by wr_omega)]
    have hcsr : ValidCSROff (offC.take (np + 1)) (edgesC.take pos) np :=
      ⟨by rw [List.length_take, Nat.min_eq_left hnp1_le],
       by rw [htake_getD 0 (Nat.zero_lt_succ np)]; exact hinv.off_zero,
       by rw [htake_getD np (Nat.lt_succ_self np), hinv.off_end, List.length_take, hinv.len_edges,
            Nat.min_eq_left hpos_le_e],
       fun r hr => by rw [htake_getD r (by wr_omega), htake_getD (r + 1) (by wr_omega)]; exact hinv.off_mono r hr⟩
    sep_run
    refine ⟨hinv.len_off, hinv.len_edges, hinv.hnp, by rw [hinv.off_end]; exact hpos_le,
      by rw [hinv.off_end]; exact hcsr, by rw [hinv.off_end]; exact hinv.emit_nd, ?_, ?_, ?_, ?_⟩
    · intro e he; rw [hinv.off_end] at he
      obtain ⟨p, hp, rfl⟩ := hinv.emit_sub e he; exact (hmap_lt_d p hp).1
    · intro r hr; rw [hinv.off_end, hslice_take r hr]
      obtain ⟨hge2, X, hXk, hXall, p', hp'm, hp'not, hp'X⟩ := hinv.parts r hr
      exact ⟨hge2, X, hXk, hXall, I.elig.getD (I.ord.getD p' 0) 0, (hmap_lt_d p' hp'm).1, hp'not, hp'X⟩
    · intro r₁ hr₁ r₂ hr₂ hne e₁ he₁ e₂ he₂
      rw [hinv.off_end, hslice_take r₁ hr₁] at he₁
      rw [hinv.off_end, hslice_take r₂ hr₂] at he₂
      exact hinv.distinctX r₁ hr₁ r₂ hr₂ hne e₁ he₁ e₂ he₂
    · intro Y
      by_cases hYk : I.k ≤ Y.card
      · exact Or.inl (le_trans (hnoGeK Y hYk) (by wr_omega))
      · have hYlt : Y.card < I.k := by wr_omega
        have hcc_eq : I.H.classCount Y =
            ((Finset.range I.m).filter fun q => I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = Y).card := by
          unfold HGraph.classCount
          rw [hHedges]
          symm
          refine Finset.card_bij (fun q _ => I.elig.getD (I.ord.getD q 0) 0) ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
            exact ⟨(hmap_lt_d q hq.1).1, hq.2⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
            exact hmap_inj q₁ hq₁.1 q₂ hq₂.1 heq
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_range] at he
            have he_mem_elig : e ∈ I.elig.take I.m := by
              rw [heligEq, List.mem_filter]; exact ⟨List.mem_range.mpr he.1, by simp [he.2, hYlt]⟩
            obtain ⟨id, hid_lt, hid_eq⟩ := List.mem_iff_getElem.mp he_mem_elig
            have hid_m : id < I.m := by rw [List.length_take] at hid_lt; wr_omega
            have hid_in_ord : id ∈ I.ord := hordPerm.symm.subset (List.mem_range.mpr hid_m)
            obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hid_in_ord
            refine ⟨q, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨by wr_omega, ?_⟩
              rw [List.getD_eq_getElem _ _ hq_lt, hq_eq, List.getD_eq_getElem _ _ (by wr_omega)]
              rw [List.getElem_take] at hid_eq; rw [hid_eq]; exact he.2
            · rw [List.getD_eq_getElem _ _ hq_lt, hq_eq, List.getD_eq_getElem _ _ (by wr_omega)]
              rw [List.getElem_take] at hid_eq; exact hid_eq
        rw [hcc_eq]
        by_cases hemp : ((Finset.range I.m).filter fun q => I.H.inc (I.elig.getD (I.ord.getD q 0) 0) = Y).Nonempty
        · obtain ⟨p, hp⟩ := hemp
          simp only [Finset.mem_filter, Finset.mem_range] at hp
          have hcov := hinv.covered p hp.1
          dsimp only at hcov
          rw [hp.2] at hcov
          rcases hcov with hle2 | ⟨r, hr, h1, h2⟩
          · exact Or.inl hle2
          · right; refine ⟨r, hr, ?_, ?_⟩
            · rw [hinv.off_end, hslice_take r hr]; exact h1
            · rw [hinv.off_end, hslice_take r hr]; exact h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Or.inl (Nat.zero_le 2)
  · refine ⟨Nat.zero_le _, le_refl _, le_refl _, by rw [List.length_set], rfl,
      by rw [hg_getD_set_self h0_off], by rw [hg_getD_set_self h0_off],
      fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => by simp at h, by simp, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩

end MinorDecomp
