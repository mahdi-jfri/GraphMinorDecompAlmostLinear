module

public import MinorDecomp.Folio.RocTableOps
public import MinorDecomp.Folio.RocEarlyScan
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Table & named-adjacency Word-RAM helpers for the rows-or-clique step of Lemma 14.1
(`RocBagHelpers`)

This file implements and verifies three linear-time Word-RAM utilities used by the postorder pass
and root read of **the rows-or-clique step of Lemma 14.1** (Section 14) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **`rocBuildNamedAdj`:** given `J.encode` and a nodup list `S` of vertices `< J.n`, writes the
   `|S| × |S|` named-adjacency matrix `namedAdjMatrix J S` at `hp` in `O(J.size + |S|^2 + 1)` time.
2. **`rocCopyOneRowSkipWit` & `rocStripWitnesses`:** given a model-mode table
   `encodeFolioTable entries`, copies only the row headers `encodeConcreteRows (entries.map Prod.fst)`
   to `outBuf` (skipping each `RowWitness.encode` via `rocSkipEncLists`), so non-root bags in model
   mode can feed `TableOpsContract.tableToGraph` directly.
3. **`rocRowDetailScan` & `rocFilterValRows`:** given a value-mode table
   `encodeConcreteRows rows` of detail `d' ≥ d`, filters out rows with `R.detail > d` in linear
   time and proves `IsFolioRows.filter_detail_le`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Named adjacency matrix builder (`rocBuildNamedAdj`) -/

/-- Partial named-adjacency matrix built from the first `e` edges of `J`. -/
noncomputable def rocNamedAdjPrefix (J : Graph) (S : List ℕ) (e : ℕ) : List ℕ :=
  letI := Classical.propDecidable
  (List.range S.length).flatMap fun i =>
    (List.range S.length).map fun j =>
      if (S.getD i 0 ≠ S.getD j 0) ∧
          ∃ ed ∈ J.edges.take e, Joins ed (S.getD i 0) (S.getD j 0) then 1 else 0

private lemma rocNamedAdjPrefix_length (J : Graph) (S : List ℕ) (e : ℕ) :
    (rocNamedAdjPrefix J S e).length = S.length * S.length := by
  unfold rocNamedAdjPrefix
  rw [List.length_flatMap]
  have hmap : ((List.range S.length).map fun i =>
      ((List.range S.length).map fun j =>
        @ite ℕ ((S.getD i 0 ≠ S.getD j 0) ∧
          ∃ ed ∈ J.edges.take e, Joins ed (S.getD i 0) (S.getD j 0))
          (Classical.propDecidable _) 1 0).length) =
      List.replicate S.length S.length := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma rocNamedAdjPrefix_zero (J : Graph) (S : List ℕ) :
    rocNamedAdjPrefix J S 0 = List.replicate (S.length * S.length) 0 := by
  apply List.ext_getElem
  · rw [rocNamedAdjPrefix_length, List.length_replicate]
  · intro idx h1 _
    rw [List.getElem_replicate]
    wr_set x := (rocNamedAdjPrefix J S 0)[idx]'h1
    have hmem : x ∈ rocNamedAdjPrefix J S 0 := List.getElem_mem h1
    simp only [rocNamedAdjPrefix, List.mem_flatMap, List.mem_range, List.mem_map, List.take_zero,
      List.not_mem_nil, false_and, exists_false, and_false, ↓reduceIte] at hmem
    obtain ⟨_, _, _, _, hEq⟩ := hmem
    exact hEq.symm

private lemma rocNamedAdjPrefix_all (J : Graph) (S : List ℕ) :
    rocNamedAdjPrefix J S J.m = namedAdjMatrix J S := by
  unfold rocNamedAdjPrefix namedAdjMatrix
  apply List.flatMap_congr; intro i _
  apply List.map_congr_left; intro j _
  rw [show J.m = J.edges.length from rfl, List.take_length]; rfl

private lemma flatMap_range_getElem (k : ℕ) (f : ℕ → List ℕ) (m : ℕ)
    (hlen : ∀ i < k, (f i).length = m) {r c : ℕ} (hr : r < k) (hc : c < m) :
    ((List.range k).flatMap f)[r * m + c]'(by
        rw [List.length_flatMap]
        have hm : ((List.range k).map fun i => (f i).length) = List.replicate k m := by
          apply List.ext_getElem
          · simp
          · intro i hi _; simp [hlen i (by simpa using hi)]
        rw [hm, List.sum_replicate, smul_eq_mul]
        have h1 : (r + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega) =
      (f r)[c]'(by rw [hlen r hr]; exact hc) := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have heq : (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [heq]
    have hpref_len : ((List.range k).flatMap f).length = k * m := by
      rw [List.length_flatMap]
      have hm : ((List.range k).map fun i => (f i).length) = List.replicate k m := by
        apply List.ext_getElem
        · simp
        · intro i hi _; simp [hlen i (by simp at hi; wr_omega)]
      rw [hm, List.sum_replicate, smul_eq_mul]
    by_cases hrk : r < k
    · have hlt : r * m + c < ((List.range k).flatMap f).length := by
        rw [hpref_len]
        have h1 : (r + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      rw [List.getElem_append_left hlt]
      exact ih (fun i hi => hlen i (by wr_omega)) hrk
    · have hr_eq : r = k := by wr_omega
      subst hr_eq
      have hge : ((List.range r).flatMap f).length ≤ r * m + c := by rw [hpref_len]; wr_omega
      rw [List.getElem_append_right hge]
      congr 1; wr_omega

private lemma rocNamedAdjPrefix_getElem (J : Graph) (S : List ℕ) (e : ℕ)
    {r c : ℕ} (hr : r < S.length) (hc : c < S.length) :
    (rocNamedAdjPrefix J S e)[r * S.length + c]'(by
        rw [rocNamedAdjPrefix_length]; wr_nlinarith) =
      @ite ℕ ((S.getD r 0 ≠ S.getD c 0) ∧
        ∃ ed ∈ J.edges.take e, Joins ed (S.getD r 0) (S.getD c 0))
        (Classical.propDecidable _) 1 0 := by
  classical
  have h1 := flatMap_range_getElem S.length (fun i => (List.range S.length).map fun j =>
      if (S.getD i 0 ≠ S.getD j 0) ∧
        ∃ ed ∈ J.edges.take e, Joins ed (S.getD i 0) (S.getD j 0) then 1 else 0)
    S.length (fun _ _ => by simp) hr hc
  simpa [rocNamedAdjPrefix] using h1

private lemma getElem_idx_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma rocNamedAdjPrefix_succ_skip {J : Graph} {S : List ℕ} {e : ℕ} (he : e < J.m)
    (hskip : (J.edges[e]'he).1 = (J.edges[e]'he).2 ∨
      (J.edges[e]'he).1 ∉ S ∨ (J.edges[e]'he).2 ∉ S) :
    rocNamedAdjPrefix J S (e + 1) = rocNamedAdjPrefix J S e := by
  classical
  apply List.ext_getElem
  · rw [rocNamedAdjPrefix_length, rocNamedAdjPrefix_length]
  · intro idx h1 h2
    have hidx : idx < S.length * S.length := by rwa [rocNamedAdjPrefix_length] at h1
    have hs_pos : 0 < S.length := by
      by_contra h0; have : S.length = 0 := by wr_omega
      simp [this] at hidx
    let r := idx / S.length
    let c := idx % S.length
    have hr : r < S.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hc : c < S.length := Nat.mod_lt idx hs_pos
    have hrc : r * S.length + c = idx := by
      have := Nat.div_add_mod idx S.length; rw [Nat.mul_comm] at this; exact this
    have hl1 : (rocNamedAdjPrefix J S (e + 1))[idx]'h1 =
        (rocNamedAdjPrefix J S (e + 1))[r * S.length + c]'(by rw [rocNamedAdjPrefix_length]; wr_nlinarith) :=
      getElem_idx_eq _ _ hrc.symm
    have hl2 : (rocNamedAdjPrefix J S e)[idx]'h2 =
        (rocNamedAdjPrefix J S e)[r * S.length + c]'(by rw [rocNamedAdjPrefix_length]; wr_nlinarith) :=
      getElem_idx_eq _ _ hrc.symm
    rw [hl1, hl2, rocNamedAdjPrefix_getElem J S (e + 1) hr hc, rocNamedAdjPrefix_getElem J S e hr hc]
    congr 1; apply propext
    rw [List.take_succ_eq_append_getElem he]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hne, ed, hed | rfl, hj⟩
      · exact ⟨hne, ed, hed, hj⟩
      · exfalso
        have hr_mem : S.getD r 0 ∈ S := by
          rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
        have hc_mem : S.getD c 0 ∈ S := by
          rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
        rcases hskip with heq | h1' | h2'
        · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (by rw [← h1, ← h2, heq])
        · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1' (h1.symm ▸ hr_mem)
          · exact h1' (h1.symm ▸ hc_mem)
        · rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2' (h2.symm ▸ hc_mem)
          · exact h2' (h2.symm ▸ hr_mem)
    · rintro ⟨hne, ed, hed, hj⟩
      exact ⟨hne, ed, Or.inl hed, hj⟩

private lemma rocNamedAdjPrefix_succ_set {J : Graph} {S : List ℕ} (hnd : S.Nodup)
    {e pu pv : ℕ} (he : e < J.m) (hne : (J.edges[e]'he).1 ≠ (J.edges[e]'he).2)
    (hpu : pu < S.length) (hpv : pv < S.length)
    (hu : S.getD pu 0 = (J.edges[e]'he).1) (hv : S.getD pv 0 = (J.edges[e]'he).2) :
    rocNamedAdjPrefix J S (e + 1) =
      ((rocNamedAdjPrefix J S e).set (pu * S.length + pv) 1).set (pv * S.length + pu) 1 := by
  classical
  apply List.ext_getElem
  · simp [rocNamedAdjPrefix_length]
  · intro idx h1 h2
    have hidx : idx < S.length * S.length := by rwa [rocNamedAdjPrefix_length] at h1
    have hs_pos : 0 < S.length := by
      by_contra h0; have : S.length = 0 := by wr_omega
      simp [this] at hidx
    let r := idx / S.length
    let c := idx % S.length
    have hr : r < S.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hc : c < S.length := Nat.mod_lt idx hs_pos
    have hrc : r * S.length + c = idx := by
      have := Nat.div_add_mod idx S.length; rw [Nat.mul_comm] at this; exact this
    have hlen_e : (rocNamedAdjPrefix J S e).length = S.length * S.length := rocNamedAdjPrefix_length J S e
    have hidx1 : pu * S.length + pv < S.length * S.length := by wr_nlinarith
    have hidx2 : pv * S.length + pu < S.length * S.length := by wr_nlinarith
    by_cases h2eq : pv * S.length + pu = idx
    · have hl1 : (rocNamedAdjPrefix J S (e + 1))[idx]'h1 =
          (rocNamedAdjPrefix J S (e + 1))[pv * S.length + pu]'(by rw [rocNamedAdjPrefix_length]; exact hidx2) :=
        getElem_idx_eq _ _ h2eq.symm
      have hr2 : (((rocNamedAdjPrefix J S e).set (pu * S.length + pv) 1).set (pv * S.length + pu) 1)[idx]'h2 = 1 := by
        rw [getElem_idx_eq h2 (by simp [hlen_e]; exact hidx2) h2eq.symm, List.getElem_set_self]
      rw [hl1, hr2, rocNamedAdjPrefix_getElem J S (e + 1) hpv hpu]
      have hcond : (S.getD pv 0 ≠ S.getD pu 0) ∧
          ∃ ed ∈ J.edges.take (e + 1), Joins ed (S.getD pv 0) (S.getD pu 0) :=
        ⟨by rw [hu, hv]; exact hne.symm, J.edges[e]'he,
          by rw [List.take_succ_eq_append_getElem he]; simp,
          Or.inr ⟨hu.symm, hv.symm⟩⟩
      split_ifs; rfl
    · rw [List.getElem_set_ne h2eq]
      by_cases h1eq : pu * S.length + pv = idx
      · have hl1 : (rocNamedAdjPrefix J S (e + 1))[idx]'h1 =
            (rocNamedAdjPrefix J S (e + 1))[pu * S.length + pv]'(by rw [rocNamedAdjPrefix_length]; exact hidx1) :=
          getElem_idx_eq _ _ h1eq.symm
        have hr1 : ((rocNamedAdjPrefix J S e).set (pu * S.length + pv) 1)[idx]'(by simp [hlen_e]; exact hidx) = 1 := by
          rw [getElem_idx_eq (by simp [hlen_e]; exact hidx) (by simp [hlen_e]; exact hidx1) h1eq.symm,
            List.getElem_set_self]
        rw [hl1, hr1, rocNamedAdjPrefix_getElem J S (e + 1) hpu hpv]
        have hcond : (S.getD pu 0 ≠ S.getD pv 0) ∧
            ∃ ed ∈ J.edges.take (e + 1), Joins ed (S.getD pu 0) (S.getD pv 0) :=
          ⟨by rw [hu, hv]; exact hne, J.edges[e]'he,
            by rw [List.take_succ_eq_append_getElem he]; simp,
            Or.inl ⟨hu.symm, hv.symm⟩⟩
        split_ifs; rfl
      · rw [List.getElem_set_ne h1eq]
        have hl1 : (rocNamedAdjPrefix J S (e + 1))[idx]'h1 =
            (rocNamedAdjPrefix J S (e + 1))[r * S.length + c]'(by rw [rocNamedAdjPrefix_length]; wr_nlinarith) :=
          getElem_idx_eq _ _ hrc.symm
        have hr0 : (rocNamedAdjPrefix J S e)[idx]'(by rw [hlen_e]; exact hidx) =
            (rocNamedAdjPrefix J S e)[r * S.length + c]'(by rw [rocNamedAdjPrefix_length]; wr_nlinarith) :=
          getElem_idx_eq _ _ hrc.symm
        rw [hl1, hr0, rocNamedAdjPrefix_getElem J S (e + 1) hr hc, rocNamedAdjPrefix_getElem J S e hr hc]
        congr 1; apply propext
        rw [List.take_succ_eq_append_getElem he]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hne', ed, hed | rfl, hj⟩
          · exact ⟨hne', ed, hed, hj⟩
          · exfalso
            rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · have hr_eq := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hr)
                (Finset.mem_range.mpr hpu) (h1'.symm.trans hu.symm)
              have hc_eq := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hc)
                (Finset.mem_range.mpr hpv) (h2'.symm.trans hv.symm)
              exact h1eq (by rw [← hrc, hr_eq, hc_eq])
            · have hr_eq := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hr)
                (Finset.mem_range.mpr hpv) (h2'.symm.trans hv.symm)
              have hc_eq := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hc)
                (Finset.mem_range.mpr hpu) (h1'.symm.trans hu.symm)
              exact h2eq (by rw [← hrc, hr_eq, hc_eq])
        · rintro ⟨hne', ed, hed, hj⟩
          exact ⟨hne', ed, Or.inl hed, hj⟩

/-- Position table for `S` inside `0..n - 1`: `pos[v] = S.idxOf v` if `v ∈ S`, else `S.length`. -/
private def sPosList (n : ℕ) (S : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ S.take k then (S.take k).idxOf v else S.length

private lemma sPosList_length (n : ℕ) (S : List ℕ) (k : ℕ) : (sPosList n S k).length = n := by
  simp [sPosList]

private lemma sPosList_zero (n : ℕ) (S : List ℕ) : sPosList n S 0 = List.replicate n S.length := by
  apply List.ext_getElem <;> simp [sPosList]

private lemma sPosList_set_succ {n : ℕ} {S : List ℕ} (hnd : S.Nodup) (hSlt : ∀ v ∈ S, v < n)
    {k : ℕ} (hk : k < S.length) :
    (sPosList n S k).set (S[k]'hk) k = sPosList n S (k + 1) := by
  have htake_nd : (S.take (k + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hSk_lt : S[k]'hk < n := hSlt _ (List.getElem_mem hk)
  apply List.ext_getElem
  · simp [sPosList_length]
  · intro v hv1 hv2
    have hvn : v < n := by simpa [sPosList_length] using hv2
    by_cases hveq : S[k]'hk = v
    · subst hveq
      rw [List.getElem_set_self]
      simp only [sPosList, List.getElem_map, List.getElem_range]
      have hmem : S[k]'hk ∈ S.take (k + 1) := by
        rw [List.take_succ_eq_append_getElem hk]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      simp only [hmem, ↓reduceIte]
      have hget : (S.take (k + 1))[k]'(by simp; wr_omega) = S[k]'hk := List.getElem_take
      rw [← hget]
      exact (List.Nodup.idxOf_getElem htake_nd k (by simp; wr_omega)).symm
    · rw [List.getElem_set_ne hveq]
      simp only [sPosList, List.getElem_map, List.getElem_range]
      by_cases hmem : v ∈ S.take k
      · have hmem1 : v ∈ S.take (k + 1) := by
          rw [List.take_succ_eq_append_getElem hk]; exact List.mem_append_left _ hmem
        simp only [hmem, hmem1, ↓reduceIte]
        have hidx_lt : (S.take k).idxOf v < (S.take k).length := List.idxOf_lt_length_of_mem hmem
        have htake_eq := List.take_succ_eq_append_getElem hk
        have hget_v : (S.take (k + 1))[(S.take k).idxOf v]'(by simp at hidx_lt ⊢; wr_omega) = v := by
          simp only [htake_eq, List.getElem_append_left hidx_lt, List.getElem_idxOf hidx_lt]
        conv_rhs => rw [← hget_v]
        exact (List.Nodup.idxOf_getElem htake_nd _ _).symm
      · have hnot1 : v ∉ S.take (k + 1) := by
          rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
          rintro (h | h)
          · exact hmem h
          · exact hveq h.symm
        simp only [hmem, hnot1, ↓reduceIte]

/-- Build `namedAdjMatrix J S` at `hp` (using `J.n` scratch words at `hp + S.length * S.length`),
returning `hp + S.length * S.length + J.n`. -/
wram_def rocBuildNamedAdj (fillP : ℕ) (jPtr, sPtr, sLen, hp) {
  jn := mem[jPtr]
  jm := mem[jPtr + 1]
  a2 := sLen * sLen
  posBuf := hp + a2
  ign := fillP(posBuf, jn, sLen)
  for i in 0 .. sLen {
    v := mem[sPtr + i]
    mem[posBuf + v] := i
  }
  for e in 0 .. jm {
    u := mem[jPtr + 2 + e + e]
    v := mem[jPtr + 2 + e + e + 1]
    if u == v {
      skip
    } else {
      pu := mem[posBuf + u]
      pv := mem[posBuf + v]
      if pu < sLen {
        if pv < sLen {
          mem[hp + pu * sLen + pv] := 1
          mem[hp + pv * sLen + pu] := 1
        } else { skip }
      } else { skip }
    }
  }
  return posBuf + jn
}

/-- Named input for `rocBuildNamedAdjSpec`. -/
structure RocNamedAdjInput where
  J : Graph
  S : List ℕ
  hnd : S.Nodup
  jPtr : ℕ
  sPtr : ℕ
  hp : ℕ

/-- Cost of `rocBuildNamedAdj`. -/
def rocBuildNamedAdjCost (n m a : ℕ) : ℕ :=
  40 * n + 85 * m + 40 * a + 150

/-- Specification of `rocBuildNamedAdj`. -/
def rocBuildNamedAdjSpec (w : ℕ) : Spec RocNamedAdjInput where
  pre := fun inp args =>
    let a := inp.S.length
    let sp := a * a + inp.J.n
    ⌜args = [inp.jPtr, inp.sPtr, a, inp.hp] ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.S, v < inp.J.n) ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.sPtr + a < 2 ^ w ∧
      inp.hp + sp < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sPtr inp.S *
    Assn.free inp.hp sp *
    $ (rocBuildNamedAdjCost inp.J.n inp.J.m a : ℤ)
  post := fun inp args v =>
    let a := inp.S.length
    ⌜args = [inp.jPtr, inp.sPtr, a, inp.hp] ∧
      v = inp.hp + a * a + inp.J.n⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.hp (namedAdjMatrix inp.J inp.S) *
    Assn.block (inp.hp + a * a) inp.J.n

theorem rocBuildNamedAdj_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hproc : p.procs[f]? = some (rocBuildNamedAdj fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20)) :
    Meets w p f (rocBuildNamedAdjSpec w) := by
  sep_enter ⟨J, S, hnd, jPtr, sPtr, hp⟩ with hJ hSlt hjW hsW hhpW hw1
  obtain ⟨a, ha_def⟩ : ∃ x, x = S.length := ⟨_, rfl⟩
  rw [← ha_def] at hsW hhpW ⊢
  have hG_split := Wram.list_encode_eq jPtr J
  sep_apply hG_split
  sep_step -- jn := mem[jPtr]
  sep_step -- jm := mem[jPtr + 1]
  sep_apply hG_split.symm
  sep_step -- a2 := sLen * sLen
  sep_step -- posBuf := hp + a2
  have hfree_split : Assn.free hp (a * a + J.n) =
      Assn.list hp (List.replicate (a * a) 0) * Assn.list (hp + a * a) (List.replicate J.n 0) :=
    Assn.free_add' hp (a * a) J.n
  sep_apply hfree_split
  sep_step from (List.replicate J.n 0, a) -- ign := fillP(posBuf, jn, sLen)
  have hpos0 : Assn.list (hp + a * a) (List.replicate J.n a) =
      Assn.list (hp + a * a) (sPosList J.n S 0) := by
    rw [sPosList_zero, ha_def]
  sep_apply hpos0
  sep_for (fun i (v0 : ℕ) =>
    ⟨[jPtr, sPtr, a, hp, J.n, J.m, a * a, hp + a * a, 0, i, v0, 0, 0, 0, 0],
     i ≤ a,
     (25 * (a - i) + 85 * J.m + 70 : ℤ),
     [Assn.list jPtr J.encode, Assn.list sPtr S,
      Assn.list hp (List.replicate (a * a) 0),
      Assn.list (hp + a * a) (sPosList J.n S i)]⟩) with v0
  · have hiS : i < S.length := ha_def ▸ hhi
    have hv_lt : S[i]'hiS < J.n := hSlt _ (List.getElem_mem hiS)
    have hpos_len : (sPosList J.n S i).length = J.n := sPosList_length J.n S i
    sep_words
    sep_step -- v := mem[sPtr + i]
    sep_step -- mem[posBuf + v] := i
    rw [sPosList_set_succ hnd hSlt hiS]
  · have hpos_full : sPosList J.n S a = sPosList J.n S S.length := by rw [ha_def]
    have hadj0 : Assn.list hp (List.replicate (a * a) 0) =
        Assn.list hp (rocNamedAdjPrefix J S 0) := by
      rw [rocNamedAdjPrefix_zero, ha_def]
    have hG_split2 : Assn.list jPtr J.encode =
        (jPtr ↦ J.n) * ((jPtr + 1) ↦ J.m) * Assn.list (jPtr + 2) (edgeCells J.edges) := by
      simpa [Nat.add_assoc] using Wram.list_encode_eq jPtr J
    sep_apply hadj0
    sep_apply hG_split2
    sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[jPtr, sPtr, a, hp, J.n, J.m, a * a, hp + a * a, 0, a, st.1, e, st.2.1, st.2.2.1, st.2.2.2],
       e ≤ J.m,
       (75 * (J.m - e) + 30 : ℤ),
       [(jPtr ↦ J.n), ((jPtr + 1) ↦ J.m), Assn.list (jPtr + 2) (edgeCells J.edges),
        Assn.list sPtr S,
        Assn.list hp (rocNamedAdjPrefix J S e),
        Assn.list (hp + a * a) (sPosList J.n S S.length)]⟩) with ⟨v0, u0, pu0, pv0⟩
    · have he_lt : e < J.edges.length := hhi
      have hedge_lt := hJ _ (List.getElem_mem he_lt)
      wr_set u := (J.edges[e]'he_lt).1
      wr_set v := (J.edges[e]'he_lt).2
      have hec_len : (edgeCells J.edges).length = 2 * J.m := by
        rw [length_edgeCells]; unfold Graph.m; wr_omega
      have hec_get : ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length),
          (edgeCells L)[k + k]'(by rw [length_edgeCells]; wr_omega) = (L[k]'hk).1 ∧
          (edgeCells L)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) = (L[k]'hk).2 := by
        intro L; induction L with
        | nil => intro _ hk; simp at hk
        | cons hd tl ih =>
          intro k hk
          cases k with
          | zero => simp [edgeCells]
          | succ k' =>
            have hk' : k' < tl.length := by simpa using hk
            have h := ih k' hk'
            change (hd.1 :: hd.2 :: edgeCells tl)[k' + 1 + (k' + 1)]'_ = tl[k'].1 ∧
              (hd.1 :: hd.2 :: edgeCells tl)[k' + 1 + (k' + 1) + 1]'_ = tl[k'].2
            exact ⟨by simpa [show k' + 1 + (k' + 1) = k' + k' + 2 by wr_omega] using h.1,
              by simpa [show k' + 1 + (k' + 1) + 1 = k' + k' + 1 + 2 by wr_omega] using h.2⟩
      have hG_enc_e := hec_get J.edges e he_lt
      have hpos_len : (sPosList J.n S S.length).length = J.n := sPosList_length J.n S S.length
      have hadj_len : (rocNamedAdjPrefix J S e).length = a * a := by
        rw [rocNamedAdjPrefix_length, ha_def]
      have hu_get : (sPosList J.n S S.length)[u]'(by rw [hpos_len]; exact hedge_lt.1) =
          if u ∈ S then S.idxOf u else S.length := by
        simp [sPosList]
      have hv_get : (sPosList J.n S S.length)[v]'(by rw [hpos_len]; exact hedge_lt.2) =
          if v ∈ S then S.idxOf v else S.length := by
        simp [sPosList]
      sep_words
      sep_step -- u := mem[jPtr + 2 + e + e]
      sep_step -- v := mem[jPtr + 2 + e + e + 1]
      rw [hu_1, hv_1, hG_enc_e.1, hG_enc_e.2]
      sep_step -- if u == v
      · sep_step -- skip
        rw [rocNamedAdjPrefix_succ_skip he_lt (Or.inl hcond)]
      · sep_step -- pu := mem[posBuf + u]
        sep_step -- pv := mem[posBuf + v]
        rw [hpu, hpv, hu_get, hv_get]
        sep_step -- if pu < sLen
        · have hu_mem : u ∈ S := by
            by_contra hnot; simp [hnot, ha_def] at hcond_1
          have hpu_lt : S.idxOf u < S.length := List.idxOf_lt_length_of_mem hu_mem
          have hpu_eq : (if u ∈ S then S.idxOf u else S.length) = S.idxOf u := by simp [hu_mem]
          rw [hpu_eq]
          sep_step -- if pv < sLen
          · have hv_mem : v ∈ S := by
              by_contra hnot; simp [hnot, ha_def] at hcond_2
            have hpv_lt : S.idxOf v < S.length := List.idxOf_lt_length_of_mem hv_mem
            have hpv_eq : (if v ∈ S then S.idxOf v else S.length) = S.idxOf v := by simp [hv_mem]
            rw [hpv_eq]
            have hidx1 : S.idxOf u * a + S.idxOf v < a * a := by
              rw [ha_def]
              have hmul : (S.idxOf u + 1) * S.length ≤ S.length * S.length :=
                Nat.mul_le_mul_right S.length (by wr_omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; wr_omega
            have hidx2 : S.idxOf v * a + S.idxOf u < a * a := by
              rw [ha_def]
              have hmul : (S.idxOf v + 1) * S.length ≤ S.length * S.length :=
                Nat.mul_le_mul_right S.length (by wr_omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; wr_omega
            sep_step -- mem[hp + pu * sLen + pv] := 1
            sep_step -- mem[hp + pv * sLen + pu] := 1
            rw [ha_def, rocNamedAdjPrefix_succ_set hnd he_lt hcond hpu_lt hpv_lt
              (getD_idxOf_of_mem hu_mem) (getD_idxOf_of_mem hv_mem)]
          · sep_step -- skip
            have hv_not : v ∉ S := by
              intro hm
              have hlt := List.idxOf_lt_length_of_mem hm
              simp only [hm, ↓reduceIte] at hcond_2; wr_omega
            rw [rocNamedAdjPrefix_succ_skip he_lt (Or.inr (Or.inr hv_not))]
        · sep_step -- skip
          have hu_not : u ∉ S := by
            intro hm
            have hlt := List.idxOf_lt_length_of_mem hm
            simp only [hm, ↓reduceIte] at hcond_1; wr_omega
          rw [rocNamedAdjPrefix_succ_skip he_lt (Or.inr (Or.inl hu_not))]
    · rw [rocNamedAdjPrefix_all]
      sep_apply hG_split2.symm
      sep_apply (Assn.list_le_block (sPosList_length J.n S S.length))
      rw [ha_def]
      sep_step -- return posBuf + jn
  · unfold rocBuildNamedAdjCost; wr_omega

/-! ## Section 2: Strip witnesses from a model-mode table (`rocStripWitnesses`) -/

/-- Copy one `ConcreteRow.encode` from `p` to `q`, skip the following `RowWitness.encode`,
and write `(pNext, qNext)` at `stPtr, stPtr + 1`. -/
wram_def rocCopyOneRowSkipWit (copyP skipListsP : ℕ) (p, q, stPtr) {
  rm := mem[p + 1]
  gLen := 2 + rm + rm
  ign := copyP(p, q, gLen)
  p1 := p + gLen
  q1 := q + gLen
  p2 := skipListsP(p1)
  lLen := p2 - p1
  ign := copyP(p1, q1, lLen)
  p3 := skipListsP(p2)
  p4 := skipListsP(p3)
  jeLen := mem[p4]
  mem[stPtr] := p4 + 1 + jeLen
  mem[stPtr + 1] := q1 + lLen
  return 0
}

/-- Named input for `rocCopyOneRowSkipWitSpec`. -/
structure RocCopyRowSkipInput where
  R : ConcreteRow
  W : RowWitness
  p : ℕ
  q : ℕ
  stPtr : ℕ
  st0 : ℕ
  st1 : ℕ

/-- Cost of `rocCopyOneRowSkipWit`. -/
def rocCopyOneRowSkipCost (R : ConcreteRow) (W : RowWitness) : ℕ :=
  55 * (R.encode.length + W.encode.length) + 180

/-- Specification of `rocCopyOneRowSkipWit`. -/
def rocCopyOneRowSkipWitSpec (w : ℕ) : Spec RocCopyRowSkipInput where
  pre := fun inp args =>
    let eLen := inp.R.encode.length + inp.W.encode.length
    ⌜args = [inp.p, inp.q, inp.stPtr] ∧
      inp.p + eLen < 2 ^ w ∧
      inp.q + inp.R.encode.length < 2 ^ w ∧
      inp.stPtr + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.p (inp.R.encode ++ inp.W.encode) *
    Assn.free inp.q inp.R.encode.length *
    (inp.stPtr ↦ inp.st0) * ((inp.stPtr + 1) ↦ inp.st1) *
    $ (rocCopyOneRowSkipCost inp.R inp.W : ℤ)
  post := fun inp args v =>
    let eLen := inp.R.encode.length + inp.W.encode.length
    ⌜args = [inp.p, inp.q, inp.stPtr] ∧ v = 0⌝ *
    Assn.list inp.p (inp.R.encode ++ inp.W.encode) *
    Assn.list inp.q inp.R.encode *
    (inp.stPtr ↦ (inp.p + eLen)) * ((inp.stPtr + 1) ↦ (inp.q + inp.R.encode.length))

private lemma encLists_length_ge (Ls : List (List ℕ)) : Ls.length ≤ (encLists Ls).length := by
  unfold encLists
  induction Ls with
  | nil => simp
  | cons L tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, encList] at ih ⊢
    wr_omega

theorem rocCopyOneRowSkipWit_meets {w : ℕ} {p : Program} {f copyP skipListsP : ℕ}
    (hproc : p.procs[f]? = some (rocCopyOneRowSkipWit copyP skipListsP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hskip : Meets w p skipListsP (rocSkipEncListsSpec w)) :
    Meets w p f (rocCopyOneRowSkipWitSpec w) := by
  sep_enter ⟨R, W, pPtr, qPtr, stPtr, st0, st1⟩ with hpW hqW hstW hw1
  have hge_len : R.graph.encode.length = 2 + R.graph.m + R.graph.m := by
    have := graph_encode_length R.graph; unfold Graph.m at this ⊢; wr_omega
  have hR_len : R.encode.length = R.graph.encode.length + (encLists R.labels).length := by
    simp [ConcreteRow.encode]
  have hW_len : W.encode.length =
      (encLists W.branches).length + (encLists W.branchTrees).length + (encList W.joinEdges).length := by
    simp [RowWitness.encode, Nat.add_assoc]
  have hsplit_p1 : Assn.list pPtr (R.encode ++ W.encode) =
      Assn.list pPtr R.graph.encode *
      Assn.list (pPtr + R.graph.encode.length) (encLists R.labels) *
      Assn.list (pPtr + R.encode.length) W.encode := by
    rw [ConcreteRow.encode, List.append_assoc, Assn.list_append, Assn.list_append]
    simp only [List.length_append, Nat.add_assoc, mul_assoc]
  have hsplit_w : Assn.list (pPtr + R.encode.length) W.encode =
      Assn.list (pPtr + R.encode.length) (encLists W.branches) *
      Assn.list (pPtr + R.encode.length + (encLists W.branches).length) (encLists W.branchTrees) *
      ((pPtr + R.encode.length + (encLists W.branches).length + (encLists W.branchTrees).length) ↦
        W.joinEdges.length) *
      Assn.list (pPtr + R.encode.length + (encLists W.branches).length +
        (encLists W.branchTrees).length + 1) W.joinEdges := by
    unfold RowWitness.encode encList
    rw [Assn.list_append, Assn.list_append, Assn.list_cons]
    simp only [List.length_append, Nat.add_assoc, mul_assoc]
  have hsplit_q : Assn.free qPtr R.encode.length =
      Assn.list qPtr (List.replicate R.graph.encode.length 0) *
      Assn.list (qPtr + R.graph.encode.length) (List.replicate (encLists R.labels).length 0) := by
    rw [hR_len, Assn.free_add]; rfl
  have hg_head := Wram.list_encode_eq pPtr R.graph
  sep_apply hsplit_p1
  sep_apply hsplit_w
  sep_apply hsplit_q
  sep_apply hg_head
  sep_step -- rm := mem[p + 1]
  sep_apply hg_head.symm
  sep_step -- gLen := 2 + rm + rm
  have hgLen_eq : gLen = R.graph.encode.length := by wr_omega
  rw [hgLen_eq]
  sep_step from (R.graph.encode, List.replicate R.graph.encode.length 0) -- copyP(p, q, gLen)
  sep_step -- p1 := p + gLen
  sep_step -- q1 := q + gLen
  sep_step from R.labels -- p2 := skipListsP(p1)
  sep_step -- lLen := p2 - p1
  sep_step from (encLists R.labels, List.replicate (encLists R.labels).length 0) -- copyP(p1, q1, lLen)
  have hp2_eq : pPtr + R.graph.encode.length + (encLists R.labels).length = pPtr + R.encode.length := by
    wr_omega
  have hp2_var : p2 = pPtr + R.encode.length := by wr_omega
  rw [hp2_var]
  sep_step from W.branches -- p3 := skipListsP(p2)
  have hp3_var : p3 = pPtr + R.encode.length + (encLists W.branches).length := by wr_omega
  rw [hp3_var]
  sep_step from W.branchTrees -- p4 := skipListsP(p3)
  have hp4_var : p4 = pPtr + R.encode.length + (encLists W.branches).length +
      (encLists W.branchTrees).length := by wr_omega
  rw [hp4_var]
  have h1 := encLists_length_ge R.labels
  have h2 := encLists_length_ge W.branches
  have h3 := encLists_length_ge W.branchTrees
  have h4 : W.joinEdges.length + 1 = (encList W.joinEdges).length := by simp [encList]
  sep_step -- jeLen := mem[p4]
  sep_step -- mem[stPtr] := p4 + 1 + jeLen
  sep_step -- mem[stPtr + 1] := q1 + lLen
  have hjoin_q : Assn.list qPtr R.graph.encode *
      Assn.list (qPtr + R.graph.encode.length) (encLists R.labels) =
      Assn.list qPtr R.encode := by
    rw [ConcreteRow.encode, Assn.list_append]
  sep_apply hjoin_q
  sep_apply hsplit_w.symm
  sep_apply hsplit_p1.symm
  sep_step -- return 0
  unfold rocCopyOneRowSkipCost; wr_omega

/-- Strip witnesses from `encodeFolioTable entries` at `tblPtr`, writing
`encodeConcreteRows (entries.map Prod.fst)` at `outBuf` (using 2 scratch words at `stPtr`), and
returning `(encodeConcreteRows (entries.map Prod.fst)).length`. -/
wram_def rocStripWitnesses (copyOneP : ℕ) (tblPtr, outBuf, stPtr) {
  cnt := mem[tblPtr]
  mem[outBuf] := cnt
  mem[stPtr] := tblPtr + 1
  mem[stPtr + 1] := outBuf + 1
  for i in 0 .. cnt {
    p := mem[stPtr]
    q := mem[stPtr + 1]
    ign := copyOneP(p, q, stPtr)
    skip
  }
  qEnd := mem[stPtr + 1]
  return qEnd - outBuf
}

/-- Named input for `rocStripWitnessesSpec`. -/
structure RocStripWitnessesInput where
  entries : List (ConcreteRow × RowWitness)
  tblPtr : ℕ
  outBuf : ℕ
  outCap : ℕ
  stPtr : ℕ
  st0 : ℕ
  st1 : ℕ

/-- Cost of `rocStripWitnesses`. -/
def rocStripWitnessesCost (encLen : ℕ) : ℕ :=
  230 * encLen + 120

/-- Specification of `rocStripWitnesses`. -/
def rocStripWitnessesSpec (w : ℕ) : Spec RocStripWitnessesInput where
  pre := fun inp args =>
    let enc := encodeFolioTable inp.entries
    let rowsEnc := encodeConcreteRows (inp.entries.map Prod.fst)
    ⌜args = [inp.tblPtr, inp.outBuf, inp.stPtr] ∧
      rowsEnc.length ≤ inp.outCap ∧
      inp.tblPtr + enc.length < 2 ^ w ∧
      inp.outBuf + inp.outCap < 2 ^ w ∧
      inp.stPtr + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.tblPtr enc *
    Assn.free inp.outBuf inp.outCap *
    (inp.stPtr ↦ inp.st0) * ((inp.stPtr + 1) ↦ inp.st1) *
    $ (rocStripWitnessesCost enc.length : ℤ)
  post := fun inp args v =>
    let enc := encodeFolioTable inp.entries
    let rowsEnc := encodeConcreteRows (inp.entries.map Prod.fst)
    ⌜args = [inp.tblPtr, inp.outBuf, inp.stPtr] ∧
      v = rowsEnc.length⌝ *
    Assn.list inp.tblPtr enc *
    Assn.list inp.outBuf rowsEnc *
    Assn.free (inp.outBuf + rowsEnc.length) (inp.outCap - rowsEnc.length) *
    Assn.block inp.stPtr 2

private lemma encodeFolioTable_tail_ge (entries : List (ConcreteRow × RowWitness)) :
    entries.length ≤ (entries.flatMap fun e => e.1.encode ++ e.2.encode).length := by
  induction entries with
  | nil => simp
  | cons e tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hpos := ConcreteRow.encode_length_pos e.1
    wr_omega

theorem rocStripWitnesses_meets {w : ℕ} {p : Program} {f copyOneP : ℕ}
    (hproc : p.procs[f]? = some (rocStripWitnesses copyOneP))
    (hcopyOne : Meets w p copyOneP (rocCopyOneRowSkipWitSpec w)) :
    Meets w p f (rocStripWitnessesSpec w) := by
  sep_enter ⟨entries, tblPtr, outBuf, outCap, stPtr, st0, st1⟩ with hcap htblW houtW hstW hw1
  obtain ⟨enc, henc_def⟩ : ∃ x, x = encodeFolioTable entries := ⟨_, rfl⟩
  obtain ⟨rowsEnc, hrowsEnc_def⟩ : ∃ x, x = encodeConcreteRows (entries.map Prod.fst) := ⟨_, rfl⟩
  rw [← henc_def] at htblW ⊢
  rw [← hrowsEnc_def] at hcap
  have henc_pos : 1 ≤ enc.length := by rw [henc_def]; simp [encodeFolioTable]
  have htbl_cons : Assn.list tblPtr enc =
      (tblPtr ↦ entries.length) *
      Assn.list (tblPtr + 1) (entries.flatMap fun e => e.1.encode ++ e.2.encode) := by
    rw [henc_def]; exact Assn.list_cons tblPtr entries.length _
  have hout_pos : 1 ≤ outCap := by
    have : 1 ≤ rowsEnc.length := by rw [hrowsEnc_def]; simp [encodeConcreteRows]
    wr_omega
  have hout_split : Assn.free outBuf outCap =
      (outBuf ↦ 0) * Assn.free (outBuf + 1) (outCap - 1) := by
    have hf1 : Assn.free outBuf 1 = (outBuf ↦ 0) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    conv_lhs => rw [show outCap = 1 + (outCap - 1) by wr_omega, Assn.free_add', hf1]
  sep_apply htbl_cons
  sep_step -- cnt := mem[tblPtr]
  sep_apply htbl_cons.symm
  sep_apply hout_split
  sep_step -- mem[outBuf] := cnt
  sep_step -- mem[stPtr] := tblPtr + 1
  sep_step -- mem[stPtr + 1] := outBuf + 1
  sep_for (fun i (st : ℕ × ℕ) =>
    let prefE := ((entries.take i).flatMap fun e => e.1.encode ++ e.2.encode)
    let sufE := ((entries.drop i).flatMap fun e => e.1.encode ++ e.2.encode)
    let prefR := ((entries.take i).flatMap fun e => e.1.encode)
    ⟨[tblPtr, outBuf, stPtr, entries.length, i, st.1, st.2, 0, 0],
     i ≤ entries.length,
     (215 * sufE.length + 50 : ℤ),
     [Assn.list tblPtr enc,
      (outBuf ↦ entries.length),
      Assn.list (outBuf + 1) prefR,
      Assn.free (outBuf + 1 + prefR.length) (outCap - 1 - prefR.length),
      (stPtr ↦ (tblPtr + 1 + prefE.length)),
      ((stPtr + 1) ↦ (outBuf + 1 + prefR.length))]⟩) with ⟨p0, q0⟩
  · wr_set e := entries[i]'hhi
    wr_set prefE := ((entries.take i).flatMap fun e => e.1.encode ++ e.2.encode)
    wr_set sufE := ((entries.drop i).flatMap fun e => e.1.encode ++ e.2.encode)
    wr_set restE := ((entries.drop (i + 1)).flatMap fun e => e.1.encode ++ e.2.encode)
    wr_set prefR := ((entries.take i).flatMap fun e => e.1.encode)
    have henc_split : enc = ([entries.length] ++ prefE) ++ (e.1.encode ++ e.2.encode) ++ restE := by
      rw [henc_def]; unfold encodeFolioTable
      conv_lhs => rw [← List.take_append_drop i entries, List.drop_eq_getElem_cons hhi,
        List.flatMap_append, List.flatMap_cons]
      simp [prefE, restE, e, List.append_assoc]
    have hlist_split : Assn.list tblPtr enc =
        Assn.list tblPtr ([entries.length] ++ prefE) *
        Assn.list (tblPtr + 1 + prefE.length) (e.1.encode ++ e.2.encode) *
        Assn.list (tblPtr + 1 + prefE.length + (e.1.encode.length + e.2.encode.length)) restE := by
      rw [henc_split, Assn.list_append, Assn.list_append]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show tblPtr + (0 + 1 + prefE.length) = tblPtr + 1 + prefE.length by wr_omega,
        show tblPtr + (0 + 1 + prefE.length + (e.1.encode.length + e.2.encode.length)) =
          tblPtr + 1 + prefE.length + (e.1.encode.length + e.2.encode.length) by wr_omega]
    have hrows_sub : prefR.length + e.1.encode.length ≤ outCap - 1 := by
      have h1 : rowsEnc.length = 1 + (entries.flatMap fun x => x.1.encode).length := by
        rw [hrowsEnc_def]; unfold encodeConcreteRows
        simp only [List.length_cons, List.flatMap_map]; wr_omega
      have h2 : (entries.flatMap fun x => x.1.encode).length =
          prefR.length + e.1.encode.length + ((entries.drop (i + 1)).flatMap fun x => x.1.encode).length := by
        conv_lhs => rw [← List.take_append_drop i entries, List.drop_eq_getElem_cons hhi,
          List.flatMap_append, List.flatMap_cons]
        simp [prefR, e, Nat.add_assoc]
      wr_omega
    have hfree_q : Assn.free (outBuf + 1 + prefR.length) (outCap - 1 - prefR.length) =
        Assn.free (outBuf + 1 + prefR.length) e.1.encode.length *
        Assn.free (outBuf + 1 + prefR.length + e.1.encode.length)
          (outCap - 1 - prefR.length - e.1.encode.length) := by
      conv_lhs =>
        rw [show outCap - 1 - prefR.length =
              e.1.encode.length + (outCap - 1 - prefR.length - e.1.encode.length) by wr_omega,
          Assn.free_add']
    have hsuf_eq : sufE.length = (e.1.encode.length + e.2.encode.length) + restE.length := by
      dsimp only [sufE]; rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons]
      simp [restE, e, Nat.add_assoc]
    have hprefE_next : ((entries.take (i + 1)).flatMap fun x => x.1.encode ++ x.2.encode).length =
        prefE.length + (e.1.encode.length + e.2.encode.length) := by
      rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton]
      simp [prefE, e]
    have hprefR_next : (entries.take (i + 1)).flatMap (fun x => x.1.encode) =
        prefR ++ e.1.encode := by
      rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton]
    have henc_len : enc.length = 1 + prefE.length + (e.1.encode.length + e.2.encode.length) + restE.length := by
      rw [henc_split]; simp; wr_omega
    sep_step -- p := mem[stPtr]
    sep_step -- q := mem[stPtr + 1]
    sep_apply hlist_split
    sep_apply hfree_q
    sep_step from ⟨e.1, e.2, tblPtr + 1 + prefE.length, outBuf + 1 + prefR.length,
        stPtr, tblPtr + 1 + prefE.length, outBuf + 1 + prefR.length⟩ -- ign := copyOneP(...)
    sep_apply hlist_split.symm
    have hjoin_r : Assn.list (outBuf + 1) prefR * Assn.list (outBuf + 1 + prefR.length) e.1.encode =
        Assn.list (outBuf + 1) ((entries.take (i + 1)).flatMap fun x => x.1.encode) := by
      rw [hprefR_next, Assn.list_append]
    sep_apply hjoin_r
    have hprefR_len : ((entries.take (i + 1)).flatMap fun x => x.1.encode).length =
        prefR.length + e.1.encode.length := by
      rw [hprefR_next, List.length_append]
    simp only [Nat.add_assoc, Nat.sub_sub]
    rw [← hprefE_next, ← hprefR_len]
    sep_step -- skip
    have hpos_e : 2 ≤ e.1.encode.length + e.2.encode.length := by
      have h1 : 1 ≤ e.1.encode.length := ConcreteRow.encode_length_pos e.1
      have h2 : 1 ≤ e.2.encode.length := by simp [RowWitness.encode, encLists]
      wr_omega
    unfold rocCopyOneRowSkipCost; wr_omega
  · have htake_all : entries.take entries.length = entries := List.take_length
    have hrows_eq : (outBuf ↦ entries.length) *
        Assn.list (outBuf + 1) (entries.flatMap fun e => e.1.encode) =
        Assn.list outBuf rowsEnc := by
      rw [hrowsEnc_def]; unfold encodeConcreteRows
      rw [Assn.list_cons, List.length_map, List.flatMap_map]
    have hrows_len : rowsEnc.length = 1 + (entries.flatMap fun e => e.1.encode).length := by
      rw [hrowsEnc_def]; unfold encodeConcreteRows
      simp only [List.length_cons, List.flatMap_map]; wr_omega
    have hst_blk : (stPtr ↦ (tblPtr + 1 + (entries.flatMap fun e => e.1.encode ++ e.2.encode).length)) *
        ((stPtr + 1) ↦ (outBuf + 1 + (entries.flatMap fun e => e.1.encode).length)) ≤
        Assn.block stPtr 2 := by
      have hp1 : ∀ a v : ℕ, (a ↦ v) ≤ Assn.block a 1 := fun a v => by
        simpa using (Assn.list_le_block (a := a) (l := [v]) (n := 1) rfl)
      calc _ ≤ Assn.block stPtr 1 * Assn.block (stPtr + 1) 1 := by gcongr <;> exact hp1 _ _
        _ = Assn.block stPtr 2 := (Assn.block_add stPtr 1 1).symm
    rw [htake_all]
    sep_step -- qEnd := mem[stPtr + 1]
    sep_apply hrows_eq
    sep_apply hst_blk
    rw [show outBuf + 1 + (entries.flatMap fun e => e.1.encode).length = outBuf + rowsEnc.length by wr_omega,
      show outCap - 1 - (entries.flatMap fun e => e.1.encode).length = outCap - rowsEnc.length by wr_omega]
    dsimp only [rocStripWitnessesSpec]
    rw [← hrowsEnc_def]
    sep_step -- return qEnd - outBuf
  · have hlen_e : enc.length = 1 + (entries.flatMap fun e => e.1.encode ++ e.2.encode).length := by
      rw [henc_def]; simp [encodeFolioTable]; wr_omega
    have hge := encodeFolioTable_tail_ge entries
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero, Nat.sub_zero,
      List.drop_zero, Assn.list_nil, one_mul]
    rw [mul_comm _ Assn.gc]
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold rocStripWitnessesCost; wr_omega)) le_rfl

/-! ## Section 3: Value-mode detail-`≤ d` filter (`rocFilterValRows`) -/

/-- Filtering a detail-`d'` value-mode row list to `R.detail ≤ d` yields a valid detail-`d`
value-mode row list whenever `d ≤ d'`. -/
theorem IsFolioRows.filter_detail_le {G : Graph} {X : List ℕ} {hnd : X.Nodup} {d d' : ℕ}
    (hdd : d ≤ d') {rows : List ConcreteRow} (hrows : IsFolioRows G X hnd d' rows) :
    IsFolioRows G X hnd d (rows.filter fun R => decide (R.detail ≤ d)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨hmem, hdet⟩ := List.mem_filter.mp hR
    obtain ⟨hval, _, hmod⟩ := hrows.1 R hmem
    exact ⟨hval, of_decide_eq_true hdet, hmod⟩
  · intro i hi j hj hij hRi hRj
    have hsub := List.filter_sublist (l := rows) (p := fun R => decide (R.detail ≤ d))
    have hnd_cls : (rows.map fun R => if h : R.IsValid X.length then some (⟦R.toRow X hnd h⟧ : RowClass X.toFinset) else none).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hEq
      by_contra hne
      have ha : a.1 < rows.length := by simpa using a.2
      have hb : b.1 < rows.length := by simpa using b.2
      have hRa := (hrows.1 _ (List.getElem_mem ha)).1
      have hRb := (hrows.1 _ (List.getElem_mem hb)).1
      simp only [List.getElem_map, hRa, hRb, ↓reduceDIte, Option.some.injEq] at hEq
      exact hrows.2.1 a.1 ha b.1 hb (Fin.val_ne_of_ne hne) hRa hRb hEq
    have hnd_filt := hnd_cls.sublist (hsub.map _)
    rw [List.nodup_iff_injective_getElem] at hnd_filt
    intro hEq
    have hEq' : (rows.filter (fun R => decide (R.detail ≤ d)) |>.map
          fun R => if h : R.IsValid X.length then some (⟦R.toRow X hnd h⟧ : RowClass X.toFinset) else none)[i]'(by simpa using hi) =
        (rows.filter (fun R => decide (R.detail ≤ d)) |>.map
          fun R => if h : R.IsValid X.length then some (⟦R.toRow X hnd h⟧ : RowClass X.toFinset) else none)[j]'(by simpa using hj) := by
      simp only [List.getElem_map, hRi, hRj, ↓reduceDIte, hEq]
    exact hij (congrArg Fin.val (@hnd_filt ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hEq'))
  · intro c hc
    have hc' : c ∈ folio G X.toFinset d' := by
      unfold folio at hc ⊢
      exact ⟨le_trans hc.1 hdd, hc.2⟩
    obtain ⟨R, hRmem, hRval, rfl⟩ := hrows.2.2 c hc'
    have hdet : R.detail ≤ d := by
      rw [← ConcreteRow.toRow_detail X hnd R hRval]; exact hc.1
    exact ⟨R, List.mem_filter.mpr ⟨hRmem, decide_eq_true hdet⟩, hRval, rfl⟩

/-- Scan `encLists Ls` at `ptr`, writing `(endPtr, emptyCount)` at `stPtr, stPtr + 1`. -/
wram_def rocScanLabelsDetail (ptr, stPtr) {
  k := mem[ptr]
  pos := ptr + 1
  det := 0
  for i in 0 .. k {
    len := mem[pos]
    if len == 0 {
      det := det + 1
    } else {
      skip
    }
    pos := pos + 1 + len
  }
  mem[stPtr] := pos
  mem[stPtr + 1] := det
  return 0
}

/-- Specification of `rocScanLabelsDetail`. -/
def rocScanLabelsDetailSpec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ls, ptr, stPtr, st0, st1) args =>
    ⌜args = [ptr, stPtr] ∧
      ptr + (encLists Ls).length < 2 ^ w ∧
      stPtr + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ptr (encLists Ls) *
    (stPtr ↦ st0) * ((stPtr + 1) ↦ st1) *
    $ ((45 * Ls.length + 45 : ℕ) : ℤ)
  post := fun (Ls, ptr, stPtr, _, _) args v =>
    let emptyCnt := ((List.range Ls.length).filter fun u => (Ls.getD u []).isEmpty).length
    ⌜args = [ptr, stPtr] ∧ v = 0⌝ *
    Assn.list ptr (encLists Ls) *
    (stPtr ↦ (ptr + (encLists Ls).length)) *
    ((stPtr + 1) ↦ emptyCnt)

theorem rocScanLabelsDetail_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocScanLabelsDetail) :
    Meets w p f (rocScanLabelsDetailSpec w) := by
  sep_enter ⟨Ls, ptr, stPtr, st0, st1⟩ with hptrW hstW hw1
  have henc_pos : 1 ≤ (encLists Ls).length := by simp [encLists]
  have hcons : Assn.list ptr (encLists Ls) =
      (ptr ↦ Ls.length) * Assn.list (ptr + 1) (Ls.flatMap encList) :=
    Assn.list_cons ptr Ls.length (Ls.flatMap encList)
  sep_apply hcons
  sep_step -- k := mem[ptr]
  sep_apply hcons.symm
  sep_step -- pos := ptr + 1
  sep_step -- det := 0
  sep_for (fun i (len0 : ℕ) =>
    let prefLen := ((Ls.take i).flatMap encList).length
    let detI := ((List.range i).filter fun u => (Ls.getD u []).isEmpty).length
    ⟨[ptr, stPtr, Ls.length, ptr + 1 + prefLen, detI, i, len0],
     i ≤ Ls.length,
     (35 * (Ls.length - i) + 25 : ℤ),
     [Assn.list ptr (encLists Ls), (stPtr ↦ st0), ((stPtr + 1) ↦ st1)]⟩) with len0
  · wr_set L := Ls[i]'hhi
    wr_set pref := (Ls.take i).flatMap encList
    wr_set suf := (Ls.drop (i + 1)).flatMap encList
    have henc : encLists Ls = ([Ls.length] ++ pref) ++ (L.length :: (L ++ suf)) := by
      unfold encLists
      conv_lhs => rw [← List.take_append_drop i Ls, List.drop_eq_getElem_cons hhi,
        List.flatMap_append, List.flatMap_cons]
      simp [pref, suf, encList, L]
    have hsplit : Assn.list ptr (encLists Ls) =
        Assn.list ptr ([Ls.length] ++ pref) *
        ((ptr + 1 + pref.length) ↦ L.length) *
        Assn.list (ptr + 1 + pref.length + 1) (L ++ suf) := by
      rw [henc, Assn.list_append, Assn.list_cons]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show ptr + (0 + 1 + pref.length) = ptr + 1 + pref.length by wr_omega]
      ac_rfl
    have hpref_next : ((Ls.take (i + 1)).flatMap encList).length = pref.length + 1 + L.length := by
      rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
        List.length_append]
      simp [pref, encList, L]; wr_omega
    have hpos_w : ptr + 1 + pref.length + 1 + L.length < 2 ^ w := by
      have hlen : (encLists Ls).length = 1 + pref.length + (1 + L.length) + suf.length := by
        rw [henc]; simp [List.length_append]; wr_omega
      wr_omega
    have hdet_step : ((List.range (i + 1)).filter fun u => (Ls.getD u []).isEmpty).length =
        ((List.range i).filter fun u => (Ls.getD u []).isEmpty).length +
          if L.length = 0 then 1 else 0 := by
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
        List.getD_eq_getElem _ _ hhi]
      change _ + (if (L.isEmpty = true) then [i] else []).length = _
      cases L with
      | nil => simp
      | cons _ _ => simp
    have hdet_le : ((List.range i).filter fun u => (Ls.getD u []).isEmpty).length ≤ i :=
      le_trans (List.length_filter_le _ _) (by simp)
    have hLs_le := encLists_length_ge Ls
    sep_apply hsplit
    sep_step -- len := mem[pos]
    sep_apply hsplit.symm
    sep_step -- if len == 0
    · sep_step -- det := det + 1
      sep_step -- pos := pos + 1 + len
      rw [hdet_step]; simp [hcond, hdet]
    · sep_step -- skip
      sep_step -- pos := pos + 1 + len
      rw [hdet_step]; simp [hcond]
  · have hlen_all : (encLists Ls).length = 1 + (List.flatMap encList Ls).length := by
      simp [encLists]; wr_omega
    rw [List.take_length, show ptr + 1 + (List.flatMap encList Ls).length =
      ptr + (encLists Ls).length by wr_omega]
    sep_step -- mem[stPtr] := pos
    sep_step -- mem[stPtr + 1] := det
    sep_step -- return 0

/-- Process one row in `rocFilterValRows`: compute its detail and copy it to `q` if `detail ≤ d`,
updating `(pNext, qNext, outCnt)` at `stPtr, stPtr + 1, stPtr + 2`. -/
wram_def rocFilterOneValRow (scanLabP copyP : ℕ) (d, p, stPtr) {
  rm := mem[p + 1]
  gLen := 2 + rm + rm
  p1 := p + gLen
  ign := scanLabP(p1, stPtr + 3)
  pNext := mem[stPtr + 3]
  det := mem[stPtr + 4]
  mem[stPtr] := pNext
  if d < det {
    return 0
  } else {
    q := mem[stPtr + 1]
    cnt := mem[stPtr + 2]
    rLen := pNext - p
    ign := copyP(p, q, rLen)
    mem[stPtr + 1] := q + rLen
    mem[stPtr + 2] := cnt + 1
    return 0
  }
}

/-- Named input for `rocFilterOneValRowSpec`. -/
structure RocFilterOneRowInput where
  R : ConcreteRow
  d : ℕ
  p : ℕ
  q : ℕ
  qCap : ℕ
  outCnt : ℕ
  stPtr : ℕ
  st0 : ℕ
  st3 : ℕ
  st4 : ℕ

/-- Cost of `rocFilterOneValRow`. -/
def rocFilterOneValRowCost (R : ConcreteRow) : ℕ :=
  65 * R.encode.length + 140

/-- Specification of `rocFilterOneValRow`. -/
def rocFilterOneValRowSpec (w : ℕ) : Spec RocFilterOneRowInput where
  pre := fun inp args =>
    let rLen := inp.R.encode.length
    ⌜args = [inp.d, inp.p, inp.stPtr] ∧
      inp.R.labels.length = inp.R.graph.n ∧
      rLen ≤ inp.qCap ∧
      inp.p + rLen < 2 ^ w ∧
      inp.q + inp.qCap < 2 ^ w ∧
      inp.outCnt + 1 < 2 ^ w ∧
      inp.stPtr + 5 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.p inp.R.encode *
    Assn.free inp.q inp.qCap *
    (inp.stPtr ↦ inp.st0) * ((inp.stPtr + 1) ↦ inp.q) * ((inp.stPtr + 2) ↦ inp.outCnt) *
    ((inp.stPtr + 3) ↦ inp.st3) * ((inp.stPtr + 4) ↦ inp.st4) *
    $ (rocFilterOneValRowCost inp.R : ℤ)
  post := fun inp args v =>
    let rLen := inp.R.encode.length
    let keep := if inp.R.detail ≤ inp.d then inp.R.encode else []
    let inc := if inp.R.detail ≤ inp.d then 1 else 0
    ⌜args = [inp.d, inp.p, inp.stPtr] ∧ v = 0⌝ *
    Assn.list inp.p inp.R.encode *
    Assn.list inp.q keep *
    Assn.free (inp.q + keep.length) (inp.qCap - keep.length) *
    (inp.stPtr ↦ (inp.p + rLen)) * ((inp.stPtr + 1) ↦ (inp.q + keep.length)) *
    ((inp.stPtr + 2) ↦ (inp.outCnt + inc)) *
    ((inp.stPtr + 3) ↦ (inp.p + rLen)) * ((inp.stPtr + 4) ↦ inp.R.detail)

theorem rocFilterOneValRow_meets {w : ℕ} {p : Program} {f scanLabP copyP : ℕ}
    (hproc : p.procs[f]? = some (rocFilterOneValRow scanLabP copyP))
    (hscan : Meets w p scanLabP (rocScanLabelsDetailSpec w))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (rocFilterOneValRowSpec w) := by
  sep_enter ⟨R, d, pPtr, qPtr, qCap, outCnt, stPtr, st0, st3, st4⟩
    with hlab_len hqCap hpW hqW hcntW hstW hw1
  have hge_len : R.graph.encode.length = 2 + R.graph.m + R.graph.m := by
    have := graph_encode_length R.graph; unfold Graph.m at this ⊢; wr_omega
  have hR_len : R.encode.length = R.graph.encode.length + (encLists R.labels).length := by
    simp [ConcreteRow.encode]
  have hsplit_p : Assn.list pPtr R.encode =
      Assn.list pPtr R.graph.encode * Assn.list (pPtr + R.graph.encode.length) (encLists R.labels) := by
    rw [ConcreteRow.encode, Assn.list_append]
  have hg_head := Wram.list_encode_eq pPtr R.graph
  sep_apply hsplit_p
  sep_apply hg_head
  sep_step -- rm := mem[p + 1]
  sep_apply hg_head.symm
  sep_step -- gLen := 2 + rm + rm
  sep_step -- p1 := p + gLen
  have hgLen_eq : gLen = R.graph.encode.length := by wr_omega
  rw [hgLen_eq]
  sep_step from (R.labels, pPtr + R.graph.encode.length, stPtr + 3, st3, st4) -- ign := scanLabP(...)
  sep_apply hsplit_p.symm
  have hdet_eq : ((List.range R.labels.length).filter fun u => (R.labels.getD u []).isEmpty).length =
      R.detail := by
    rw [hlab_len]; rfl
  rw [hdet_eq, show pPtr + R.graph.encode.length + (encLists R.labels).length =
      pPtr + R.encode.length by wr_omega]
  sep_step -- pNext := mem[stPtr + 3]
  sep_step -- det := mem[stPtr + 4]
  sep_step -- mem[stPtr] := pNext
  have hL_le := encLists_length_ge R.labels
  sep_step -- if d < det
  · have hnot : ¬ (R.detail ≤ d) := by wr_omega
    dsimp only [rocFilterOneValRowSpec]
    simp only [hnot, ↓reduceIte, List.length_nil, Nat.add_zero, Nat.sub_zero]
    sep_apply (show Assn.list pPtr R.encode = Assn.list pPtr R.encode * Assn.list qPtr ([] : List ℕ) by
      rw [Assn.list_nil, mul_one])
    sep_step -- return 0
    unfold rocFilterOneValRowCost; wr_omega
  · have hle : R.detail ≤ d := by wr_omega
    have hfree_q : Assn.free qPtr qCap =
        Assn.list qPtr (List.replicate R.encode.length 0) *
        Assn.free (qPtr + R.encode.length) (qCap - R.encode.length) := by
      conv_lhs => rw [show qCap = R.encode.length + (qCap - R.encode.length) by wr_omega, Assn.free_add]
    sep_step -- q := mem[stPtr + 1]
    sep_step -- cnt := mem[stPtr + 2]
    sep_step -- rLen := pNext - p
    sep_apply hfree_q
    sep_step from (R.encode, List.replicate R.encode.length 0) -- ign := copyP(...)
    sep_step -- mem[stPtr + 1] := q + rLen
    sep_step -- mem[stPtr + 2] := cnt + 1
    dsimp only [rocFilterOneValRowSpec]
    simp only [hle, ↓reduceIte]
    sep_step -- return 0
    unfold rocFilterOneValRowCost; wr_omega

/-- Filter a value-mode table `encodeConcreteRows rows` at `tblPtr` to rows with `R.detail ≤ d`,
writing `encodeConcreteRows (rows.filter (·.detail ≤ d))` at `outBuf` (using 5 scratch words at
`stPtr`), and returning its encoded length. -/
wram_def rocFilterValRows (oneRowP : ℕ) (d, tblPtr, outBuf, stPtr) {
  cnt := mem[tblPtr]
  mem[stPtr] := tblPtr + 1
  mem[stPtr + 1] := outBuf + 1
  mem[stPtr + 2] := 0
  for i in 0 .. cnt {
    p := mem[stPtr]
    ign := oneRowP(d, p, stPtr)
    skip
  }
  outCnt := mem[stPtr + 2]
  qEnd := mem[stPtr + 1]
  mem[outBuf] := outCnt
  return qEnd - outBuf
}

/-- Named input for `rocFilterValRowsSpec`. -/
structure RocFilterValRowsInput where
  rows : List ConcreteRow
  d : ℕ
  tblPtr : ℕ
  outBuf : ℕ
  outCap : ℕ
  stPtr : ℕ

/-- Cost of `rocFilterValRows`. -/
def rocFilterValRowsCost (encLen : ℕ) : ℕ :=
  240 * encLen + 140

/-- Specification of `rocFilterValRows`. -/
def rocFilterValRowsSpec (w : ℕ) : Spec RocFilterValRowsInput where
  pre := fun inp args =>
    let enc := encodeConcreteRows inp.rows
    ⌜args = [inp.d, inp.tblPtr, inp.outBuf, inp.stPtr] ∧
      (∀ R ∈ inp.rows, R.labels.length = R.graph.n) ∧
      enc.length ≤ inp.outCap ∧
      inp.tblPtr + enc.length < 2 ^ w ∧
      inp.outBuf + inp.outCap < 2 ^ w ∧
      inp.stPtr + 5 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.tblPtr enc *
    Assn.free inp.outBuf inp.outCap *
    Assn.free inp.stPtr 5 *
    $ (rocFilterValRowsCost enc.length : ℤ)
  post := fun inp args v =>
    let enc := encodeConcreteRows inp.rows
    let outEnc := encodeConcreteRows (inp.rows.filter fun R => decide (R.detail ≤ inp.d))
    ⌜args = [inp.d, inp.tblPtr, inp.outBuf, inp.stPtr] ∧
      v = outEnc.length ∧ outEnc.length ≤ enc.length⌝ *
    Assn.list inp.tblPtr enc *
    Assn.list inp.outBuf outEnc *
    Assn.free (inp.outBuf + outEnc.length) (inp.outCap - outEnc.length) *
    Assn.block inp.stPtr 5

private lemma encodeConcreteRows_tail_ge (rows : List ConcreteRow) :
    rows.length ≤ (rows.flatMap ConcreteRow.encode).length := by
  induction rows with
  | nil => simp
  | cons R tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hpos := ConcreteRow.encode_length_pos R
    wr_omega

private lemma filter_flatMap_length_le (rows : List ConcreteRow) (d : ℕ) :
    ((rows.filter fun R => decide (R.detail ≤ d)).flatMap ConcreteRow.encode).length ≤
      (rows.flatMap ConcreteRow.encode).length := by
  induction rows with
  | nil => simp
  | cons R tl ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.length_append]
    split_ifs with h
    · simp only [List.flatMap_cons, List.length_append]; wr_omega
    · wr_omega

theorem rocFilterValRows_meets {w : ℕ} {p : Program} {f oneRowP : ℕ}
    (hproc : p.procs[f]? = some (rocFilterValRows oneRowP))
    (hone : Meets w p oneRowP (rocFilterOneValRowSpec w)) :
    Meets w p f (rocFilterValRowsSpec w) := by
  sep_enter ⟨rows, d, tblPtr, outBuf, outCap, stPtr⟩ with hlab hcap htblW houtW hstW hw1
  obtain ⟨enc, henc_def⟩ : ∃ x, x = encodeConcreteRows rows := ⟨_, rfl⟩
  rw [← henc_def] at hcap htblW ⊢
  have htbl_cons : Assn.list tblPtr enc =
      (tblPtr ↦ rows.length) * Assn.list (tblPtr + 1) (rows.flatMap ConcreteRow.encode) := by
    rw [henc_def]; exact Assn.list_cons tblPtr rows.length _
  have henc_pos : 1 ≤ enc.length := by rw [henc_def]; simp [encodeConcreteRows]
  have hout_pos : 1 ≤ outCap := by wr_omega
  have hout_split : Assn.free outBuf outCap =
      (outBuf ↦ 0) * Assn.free (outBuf + 1) (outCap - 1) := by
    have hf1 : Assn.free outBuf 1 = (outBuf ↦ 0) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    conv_lhs => rw [show outCap = 1 + (outCap - 1) by wr_omega, Assn.free_add', hf1]
  have hst5 : Assn.free stPtr 5 =
      (stPtr ↦ 0) * ((stPtr + 1) ↦ 0) * ((stPtr + 2) ↦ 0) *
      ((stPtr + 3) ↦ 0) * ((stPtr + 4) ↦ 0) := by
    simp only [show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl, Assn.free_succ, Assn.free_zero,
      mul_one, Nat.add_assoc, mul_assoc]
  sep_apply htbl_cons
  sep_step -- cnt := mem[tblPtr]
  sep_apply htbl_cons.symm
  sep_apply hout_split
  sep_apply hst5
  sep_step -- mem[stPtr] := tblPtr + 1
  sep_step -- mem[stPtr + 1] := outBuf + 1
  sep_step -- mem[stPtr + 2] := 0
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    let pref := (rows.take i).flatMap ConcreteRow.encode
    let suf := (rows.drop i).flatMap ConcreteRow.encode
    let kept := (rows.take i).filter fun R => decide (R.detail ≤ d)
    let keptEnc := kept.flatMap ConcreteRow.encode
    ⟨[d, tblPtr, outBuf, stPtr, rows.length, i, st.1, 0, 0, 0],
     i ≤ rows.length,
     (225 * suf.length + 60 : ℤ),
     [Assn.list tblPtr enc,
      (outBuf ↦ 0),
      Assn.list (outBuf + 1) keptEnc,
      Assn.free (outBuf + 1 + keptEnc.length) (outCap - 1 - keptEnc.length),
      (stPtr ↦ (tblPtr + 1 + pref.length)),
      ((stPtr + 1) ↦ (outBuf + 1 + keptEnc.length)),
      ((stPtr + 2) ↦ kept.length),
      ((stPtr + 3) ↦ st.2.1),
      ((stPtr + 4) ↦ st.2.2)]⟩) with ⟨p0, st3, st4⟩
  · wr_set R := rows[i]'hhi
    wr_set pref := (rows.take i).flatMap ConcreteRow.encode
    wr_set suf := (rows.drop i).flatMap ConcreteRow.encode
    wr_set rest := (rows.drop (i + 1)).flatMap ConcreteRow.encode
    wr_set kept := (rows.take i).filter fun R => decide (R.detail ≤ d)
    wr_set keptEnc := kept.flatMap ConcreteRow.encode
    have henc_split : enc = ([rows.length] ++ pref) ++ R.encode ++ rest := by
      rw [henc_def]; unfold encodeConcreteRows
      conv_lhs => rw [← List.take_append_drop i rows, List.drop_eq_getElem_cons hhi,
        List.flatMap_append, List.flatMap_cons]
      simp [pref, rest, R, List.append_assoc]
    have hlist_split : Assn.list tblPtr enc =
        Assn.list tblPtr ([rows.length] ++ pref) *
        Assn.list (tblPtr + 1 + pref.length) R.encode *
        Assn.list (tblPtr + 1 + pref.length + R.encode.length) rest := by
      rw [henc_split, Assn.list_append, Assn.list_append]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show tblPtr + (0 + 1 + pref.length) = tblPtr + 1 + pref.length by wr_omega,
        show tblPtr + (0 + 1 + pref.length + R.encode.length) =
          tblPtr + 1 + pref.length + R.encode.length by wr_omega]
    have henc_len : enc.length = 1 + pref.length + R.encode.length + rest.length := by
      rw [henc_split]; simp; wr_omega
    have hsuf_len : suf.length = R.encode.length + rest.length := by
      dsimp only [suf]; rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons]; simp [rest, R]
    have hkept_le : keptEnc.length ≤ pref.length := filter_flatMap_length_le (rows.take i) d
    have hkept_cnt : kept.length ≤ i := le_trans (List.length_filter_le _ _) (by simp)
    have hrows_le := encodeConcreteRows_tail_ge rows
    have henc_tail : enc.length = 1 + (rows.flatMap ConcreteRow.encode).length := by
      rw [henc_def]; simp [encodeConcreteRows]; wr_omega
    have hR_lab : R.labels.length = R.graph.n := hlab R (List.getElem_mem hhi)
    have hpos_R := ConcreteRow.encode_length_pos R
    sep_step -- p := mem[stPtr]
    sep_apply hlist_split
    sep_step from ⟨R, d, tblPtr + 1 + pref.length, outBuf + 1 + keptEnc.length,
        outCap - 1 - keptEnc.length, kept.length, stPtr, tblPtr + 1 + pref.length, st3, st4⟩
    sep_apply hlist_split.symm
    have hpref_next : ((rows.take (i + 1)).flatMap ConcreteRow.encode).length =
        pref.length + R.encode.length := by
      rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton]
      simp [pref, R]
    have hkept_next : (rows.take (i + 1)).filter (fun R => decide (R.detail ≤ d)) =
        kept ++ if R.detail ≤ d then [R] else [] := by
      rw [List.take_succ_eq_append_getElem hhi, List.filter_append, List.filter_cons, List.filter_nil]
      change kept ++ (if decide (R.detail ≤ d) = true then [R] else []) = _
      simp [decide_eq_true_eq]
    have hkeptEnc_next : ((rows.take (i + 1)).filter fun R => decide (R.detail ≤ d)).flatMap
        ConcreteRow.encode = keptEnc ++ if R.detail ≤ d then R.encode else [] := by
      rw [hkept_next, List.flatMap_append]
      split_ifs <;> simp [keptEnc]
    have hjoin_k : Assn.list (outBuf + 1) keptEnc *
        Assn.list (outBuf + 1 + keptEnc.length) (if R.detail ≤ d then R.encode else []) =
        Assn.list (outBuf + 1)
          (((rows.take (i + 1)).filter fun R => decide (R.detail ≤ d)).flatMap ConcreteRow.encode) := by
      rw [hkeptEnc_next, Assn.list_append]
    sep_apply hjoin_k
    have hlen_kn : (((rows.take (i + 1)).filter fun R => decide (R.detail ≤ d)).flatMap
        ConcreteRow.encode).length =
        keptEnc.length + (if R.detail ≤ d then R.encode else []).length := by
      rw [hkeptEnc_next, List.length_append]
    have hlen_kc : ((rows.take (i + 1)).filter fun R => decide (R.detail ≤ d)).length =
        kept.length + if R.detail ≤ d then 1 else 0 := by
      rw [hkept_next, List.length_append]; split_ifs <;> simp
    simp only [Nat.add_assoc, Nat.sub_sub]
    rw [← hpref_next, ← hlen_kn, ← hlen_kc]
    sep_step -- skip
    unfold rocFilterOneValRowCost; wr_omega
  · have htake_all : rows.take rows.length = rows := List.take_length
    rw [htake_all]
    wr_set kept := rows.filter fun R => decide (R.detail ≤ d)
    wr_set keptEnc := kept.flatMap ConcreteRow.encode
    sep_step -- outCnt := mem[stPtr + 2]
    sep_step -- qEnd := mem[stPtr + 1]
    sep_step -- mem[outBuf] := outCnt
    have hout_eq : (outBuf ↦ kept.length) * Assn.list (outBuf + 1) keptEnc =
        Assn.list outBuf (encodeConcreteRows kept) :=
      (Assn.list_cons outBuf kept.length keptEnc).symm
    have hst_blk : (stPtr ↦ (tblPtr + 1 + (rows.flatMap ConcreteRow.encode).length)) *
        ((stPtr + 1) ↦ (outBuf + 1 + keptEnc.length)) *
        ((stPtr + 2) ↦ kept.length) *
        ((stPtr + 3) ↦ st3) *
        ((stPtr + 4) ↦ st4) ≤ Assn.block stPtr 5 := by
      have hp1 : ∀ a v : ℕ, (a ↦ v) ≤ Assn.block a 1 := fun a v => by
        simpa using (Assn.list_le_block (a := a) (l := [v]) (n := 1) rfl)
      have hm : ∀ a n₁ n₂ : ℕ, Assn.block a n₁ * Assn.block (a + n₁) n₂ = Assn.block a (n₁ + n₂) :=
        fun a n₁ n₂ => (Assn.block_add a n₁ n₂).symm
      calc _ ≤ Assn.block stPtr 1 * Assn.block (stPtr + 1) 1 * Assn.block (stPtr + 2) 1 *
            Assn.block (stPtr + 3) 1 * Assn.block (stPtr + 4) 1 := by gcongr <;> exact hp1 _ _
        _ = Assn.block stPtr 5 := by
              rw [hm stPtr 1 1, show stPtr + 2 = stPtr + (1 + 1) by wr_omega, hm stPtr (1 + 1) 1,
                show stPtr + 3 = stPtr + (1 + 1 + 1) by wr_omega, hm stPtr (1 + 1 + 1) 1,
                show stPtr + 4 = stPtr + (1 + 1 + 1 + 1) by wr_omega, hm stPtr (1 + 1 + 1 + 1) 1]
    have hke_le : keptEnc.length ≤ (rows.flatMap ConcreteRow.encode).length :=
      filter_flatMap_length_le rows d
    have hout_len : (encodeConcreteRows kept).length = 1 + keptEnc.length := by
      simp [encodeConcreteRows, keptEnc]; wr_omega
    have henc_len : enc.length = 1 + (rows.flatMap ConcreteRow.encode).length := by
      rw [henc_def]; simp [encodeConcreteRows]; wr_omega
    sep_apply hout_eq
    sep_apply hst_blk
    rw [show outBuf + 1 + keptEnc.length = outBuf + (encodeConcreteRows kept).length by wr_omega,
      show outCap - 1 - keptEnc.length = outCap - (encodeConcreteRows kept).length by wr_omega]
    sep_step -- return qEnd - outBuf
    · change qEnd - outBuf = (encodeConcreteRows kept).length; wr_omega
    · rw [← henc_def]; change (encodeConcreteRows kept).length ≤ enc.length; wr_omega
  · have hlen_e : enc.length = 1 + (rows.flatMap ConcreteRow.encode).length := by
      rw [henc_def]; simp [encodeConcreteRows]; wr_omega
    have hge := encodeConcreteRows_tail_ge rows
    simp only [List.take_zero, List.filter_nil, List.flatMap_nil, List.length_nil,
      Nat.add_zero, Nat.sub_zero, List.drop_zero, Assn.list_nil, one_mul]
    rw [mul_comm _ Assn.gc]
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold rocFilterValRowsCost; wr_omega)) le_rfl

/-! ## Section 4: Linkable module `rocBagHelpersMod` -/

/-- Deterministic Word-RAM module bundling `rocBuildNamedAdj`, `rocCopyOneRowSkipWit`,
`rocStripWitnesses`, `rocScanLabelsDetail`, `rocFilterOneValRow`, and `rocFilterValRows`. -/
def rocBagHelpersMod : Module String :=
  ⟨[("rocBuildNamedAdj", fun idx => rocBuildNamedAdj (idx "fill")),
    ("rocCopyOneRowSkipWit", fun idx => rocCopyOneRowSkipWit (idx "copy") (idx "rocSkipEncLists")),
    ("rocStripWitnesses", fun idx => rocStripWitnesses (idx "rocCopyOneRowSkipWit")),
    ("rocScanLabelsDetail", fun _ => rocScanLabelsDetail),
    ("rocFilterOneValRow", fun idx => rocFilterOneValRow (idx "rocScanLabelsDetail") (idx "copy")),
    ("rocFilterValRows", fun idx => rocFilterValRows (idx "rocFilterOneValRow"))]⟩

theorem rocBagHelpersMod_noRand : rocBagHelpersMod.NoRand := by
  unfold rocBagHelpersMod; wram_no_rand

end MinorDecomp
