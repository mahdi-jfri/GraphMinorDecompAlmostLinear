module

public import MinorDecomp.Dyn.WramClosureMath
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Word-RAM Core Module `clCoreMod` for the Closure Automaton `R_{c,ℓ}`

This file implements and verifies the core deterministic Word-RAM primitives used by the closure
automaton `closureAutomaton c ℓ` (`[Dyn2023, App. A.2, Lemma A.4]`), taking `c` and `ℓ` as runtime
word arguments with fixed word size:

* `clIdxOf`: linear search returning first index or `len` (`O(len + 1)`).
* `clSortedDiff`: computes `(A \ B).sort (· ≤ ·)` (`O(la * (lb + 1) + 1)`).
* `clSortedUnion2`: computes `(A ∪ B).sort (· ≤ ·)` (`O(la + lb + 1)`).
* `clListLexLe`: decides `a = b ∨ List.Lex (· < ·) a b` (`O(la + lb + 1)`).
* `clCandLe`: decides `candLe X q₁ q₂` (`O(M * (lx + 1) + 1)`).
* `clBuildPos`, `clCheckNodup`, `clCheckIsoRow`, `clCheckIsoPerm`, `clFixBndIso`:
  decides `FixBndIso X q₁.2 q₂.2` via `odoNext` over `[r, …, r]` (`O((c+1)^c * M^2 + M * (M + lx + 1) + 1)`).
* Composed deterministic module `clCoreMod` (`clCoreMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section ClCoreProcs

private lemma block_prefix_split_cl (p a b : ℕ) (h : a ≤ b) :
    Assn.block p b = Assn.block p a * Assn.block (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega, Assn.block_add]

private lemma block_zero_cl (p : ℕ) : Assn.block p 0 = 1 := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    cases l with
    | nil => simp [Assn.list]
    | cons _ _ => simp [Assn.pure_false_mul]
  · exact le_trans (by simp [Assn.list]) (le_iSup (fun l : List ℕ => ⌜l.length = 0⌝ * Assn.list p l) [])

private lemma block_pop_one_cl (p n : ℕ) (h : 0 < n) :
    Assn.block p n = (⨆ w0 : ℕ, Assn.list p [w0]) * Assn.block (p + 1) (n - 1) := by
  have h1 : n = 1 + (n - 1) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun w0 : ℕ => Assn.list p [w0]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

private lemma idxOf_eq_length_iff_not_mem {xs : List ℕ} {x : ℕ} :
    xs.idxOf x = xs.length ↔ x ∉ xs := by
  constructor
  · intro heq hmem; have := List.idxOf_lt_length_iff.mpr hmem; wr_omega
  · intro hnot
    have hle := List.idxOf_le_length (l := xs) (a := x)
    have hnotlt : ¬ xs.idxOf x < xs.length := fun h => hnot (List.idxOf_lt_length_iff.mp h)
    wr_omega

private lemma more_zero_iff {a b la lb : ℕ} (ha : a ≤ la) (hb : b ≤ lb) :
    (if a < la then 1 else 0) + (if b < lb then 1 else 0) = 0 ↔ a = la ∧ b = lb := by
  by_cases h1 : a < la <;> by_cases h2 : b < lb <;> simp [h1, h2] <;> wr_omega

private lemma bool_nat_eq_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (1 : ℕ) else 0) = if q then 1 else 0) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at h ⊢

private lemma idxOf_le_of_getElem_cl {l : List ℕ} {i : ℕ} {x : ℕ}
    (hi : i < l.length) (h : l[i] = x) : l.idxOf x ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h
      subst h; simp [List.idxOf_cons_self]
    | succ j =>
      simp only [List.getElem_cons_succ] at h
      simp only [List.length_cons] at hi
      by_cases hax : a = x
      · subst hax; simp [List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne t (by exact fun he => hax he)]
        have := ih (by wr_omega) h
        wr_omega

lemma assn_encodeClEntry_split {c ell : ℕ} {q : ℕ × FinGraph} (p : ℕ)
    (hcard : q.2.verts.card ≤ clMaxVerts c ell) :
    Assn.list p (encodeClEntry c ell q) =
      Assn.list p [q.1, q.2.verts.card] *
      Assn.list (p + 2) (q.2.verts.sort (· ≤ ·)) *
      Assn.list (p + 2 + q.2.verts.card) (List.replicate (clMaxVerts c ell - q.2.verts.card) 0) *
      Assn.list (p + 2 + clMaxVerts c ell) (encodeClAdj (clMaxVerts c ell) q.2) := by
  unfold encodeClEntry encodeClVerts
  rw [Assn.list_append, Assn.list_append, Assn.list_append]
  have hlen_s : (q.2.verts.sort (· ≤ ·)).length = q.2.verts.card := Finset.length_sort _
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    Nat.zero_add, hlen_s]
  have hadd1 : p + (1 + 1) = p + 2 := by wr_omega
  have hadd2 : p + (1 + 1) + q.2.verts.card = p + 2 + q.2.verts.card := by wr_omega
  have hadd3 : p + (1 + 1 + (q.2.verts.card + (clMaxVerts c ell - q.2.verts.card))) =
      p + 2 + clMaxVerts c ell := by wr_omega
  rw [hadd1, hadd2, hadd3]
  ac_rfl

/-! ### 1. `clIdxOf`: linear search returning first index or `len` -/

/-- Linear search for `x` in `mem[pa .. pa + len - 1]`: returns the first index `i < len` with
`mem[pa + i] = x`, or `len` if not found (`O(len + 1)`). -/
wram_def clIdxOf (pa, len, x) {
  i := 0
  while i < len {
    v := mem[pa + i]
    if v == x {
      return i
    }
    i := i + 1
  }
  return len
}

def clIdxOfSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, x) args =>
    ⨆ pa : ℕ,
      ⌜args = [pa, xs.length, x] ∧ xs.length + 2 < 2 ^ ws⌝ * Assn.list pa xs
  post := fun (xs, x) args r =>
    ⨆ pa : ℕ,
      ⌜args = [pa, xs.length, x] ∧ r = xs.idxOf x⌝ * Assn.list pa xs

theorem clIdxOf_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clIdxOf) :
    Meets ws prog f ((clIdxOfSpec ws).withCost fun (xs, _) _ => 30 * xs.length + 30) := by
  sep_enter ⟨xs, x⟩ with hlen_lt
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pa, xs.length, x, st.1, st.2],
      st.1 ≤ xs.length ∧ ∀ j < st.1, xs.getD j 0 ≠ x,
      30 * (xs.length - st.1) + 12,
      [Assn.list pa xs]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, 0)
    with ⟨i, v0⟩
  · have hi_lt : i < xs.length := by wr_omega
    have hpa_i : pa + i < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_lt : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- v := mem[pa + i]
    sep_step -- if v == x
    · have hget : xs[i]'hi_lt = x := hcond_1
      have hidx : i = xs.idxOf x := by
        have hmem : x ∈ xs := hget ▸ List.getElem_mem hi_lt
        have hlt_idx : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr hmem
        have hge : i ≤ xs.idxOf x := by
          by_contra hlt
          have hne := hinv_1 (xs.idxOf x) (by wr_omega)
          rw [List.getD_eq_getElem _ 0 hlt_idx, List.getElem_idxOf hlt_idx] at hne
          exact hne rfl
        have hle : xs.idxOf x ≤ i := idxOf_le_of_getElem_cl hi_lt hget
        wr_omega
      sep_step -- return i
    · have hne_i : xs.getD i 0 ≠ x := by rw [List.getD_eq_getElem _ 0 hi_lt]; exact hcond_1
      sep_step -- skip
      sep_step -- i := i + 1
      intro j hj
      by_cases hji : j = i
      · subst hji; exact hne_i
      · exact hinv_1 j (by wr_omega)
  · have hi_eq : i = xs.length := by wr_omega
    have hnot_mem : x ∉ xs := by
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hne := hinv_1 j (by wr_omega)
      rw [List.getD_eq_getElem _ 0 hj] at hne
      exact hne hget
    have hidx : xs.length = xs.idxOf x := (idxOf_eq_length_iff_not_mem.mpr hnot_mem).symm
    sep_step -- return len

/-! ### 2. `clSortedDiff`: copies elements of `a` not in `b` -/

/-- Filters `mem[pa .. pa + la - 1]` into `mem[pout ..]`, keeping elements not occurring in
`mem[pb .. pb + lb - 1]`. Returns the output length (`O(la * (lb + 1) + 1)`). -/
wram_def clSortedDiff (idxOfP : ℕ) (pa, la, pb, lb, pout) {
  out := 0
  i := 0
  while i < la {
    v := mem[pa + i]
    idx := idxOfP(pb, lb, v)
    if idx == lb {
      mem[pout + out] := v
      out := out + 1
    }
    i := i + 1
  }
  return out
}

def clSortedDiffSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (as, bs, cap) args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pout : ℕ),
      ⌜args = [pa, as.length, pb, bs.length, pout] ∧
        as.length ≤ cap ∧ cap + bs.length + 16 < 2 ^ ws⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.block pout cap
  post := fun (as, bs, cap) args outLen =>
    ⨆ (pa : ℕ) (pb : ℕ) (pout : ℕ),
      let res := as.filter (fun x => decide (x ∉ bs))
      ⌜args = [pa, as.length, pb, bs.length, pout] ∧ outLen = res.length⌝ *
      Assn.list pa as * Assn.list pb bs *
      Assn.list pout res * Assn.block (pout + res.length) (cap - res.length)

private irreducible_def ClSortedDiffInv (as bs : List ℕ) (i : ℕ) (acc : List ℕ) : Prop :=
  i ≤ as.length ∧ acc = (as.take i).filter (fun x => decide (x ∉ bs))

theorem clSortedDiff_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clSortedDiff idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length)) :
    Meets ws prog f ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ =>
      as.length * (Tidx bs.length + 60) + 40) := by
  sep_enter ⟨as, bs, cap⟩ with hcap hws
  sep_apply (show Assn.block pout cap = ⨆ initO : List ℕ, ⌜initO.length = cap⌝ * Assn.list pout initO from rfl)
  sep_words
  have hcap_end : cap > 0 → pout + cap ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pout) h)
  sep_apply (show Assn.block pout cap = Assn.list pout ([] : List ℕ) * Assn.block (pout + ([] : List ℕ).length) (cap - ([] : List ℕ).length) from by simp)
  sep_step -- out := 0
  sep_step -- i := 0
  generalize hsc_def : Tidx bs.length + 60 = stepC
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pa, as.length, pb, bs.length, pout, st.2.1.length, st.1, st.2.2.1, st.2.2.2],
      ClSortedDiffInv as bs st.1 st.2.1,
      (as.length - st.1) * stepC + 12,
      [Assn.list pa as, Assn.list pb bs,
       Assn.list pout st.2.1, Assn.block (pout + st.2.1.length) (cap - st.2.1.length)]⟩ : SInv))
    (fun st => as.length - st.1)
    from (0, [], 0, 0)
    with ⟨i, acc, v0, idx0⟩
  · rw [ClSortedDiffInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_lt : i < as.length := by wr_omega
    have hacc_le : acc.length ≤ i := by
      rw [hacc_eq]; exact le_trans (List.length_filter_le _ _) (by simp)
    have hpa_i : pa + i < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_lt : i + 1 < 2 ^ ws := by wr_omega
    have htake : as.take (i + 1) = as.take i ++ [as[i]'hi_lt] := List.take_succ_eq_append_getElem hi_lt
    sep_step -- v := mem[pa + i]
    sep_step from (bs, as[i]'hi_lt) -- idx := idxOfP(pb, lb, v)
    sep_step -- if idx == lb
    · have hnot_bs : as[i]'hi_lt ∉ bs := idxOf_eq_length_iff_not_mem.mp (by rw [← hidx_1]; exact hcond_1)
      have hrem_pos : 0 < cap - acc.length := by wr_omega
      have hpout_lt : pout + acc.length < 2 ^ ws := by have := hcap_end (by wr_omega); wr_omega
      have hacc1_lt : acc.length + 1 < 2 ^ ws := by wr_omega
      sep_apply (block_pop_one_cl (pout + acc.length) (cap - acc.length) hrem_pos)
      sep_step -- seq_assoc
      sep_step -- mem[pout + out] := v
      sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [as[i]'hi_lt] =
        Assn.list pout (acc ++ [as[i]'hi_lt]) from by rw [Assn.list_append])
      sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
        Assn.block (pout + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- out := out + 1
      have hinv_next : ClSortedDiffInv as bs (i + 1) (acc ++ [as[i]'hi_lt]) := by
        rw [ClSortedDiffInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [htake, List.filter_append, ← hacc_eq]
        simp [hnot_bs]
      have hsc_eq : (stepC : ℤ) = Tidx bs.length + 60 := by rw [← hsc_def]; push_cast; ring
      sep_step -- i := i + 1
    · have hmem_bs : as[i]'hi_lt ∈ bs := by
        by_contra hnot; exact hcond_1 (by rw [hidx_1]; exact idxOf_eq_length_iff_not_mem.mpr hnot)
      sep_step -- skip
      have hinv_next : ClSortedDiffInv as bs (i + 1) acc := by
        rw [ClSortedDiffInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [htake, List.filter_append, ← hacc_eq]
        simp [hmem_bs]
      have hsc_eq : (stepC : ℤ) = Tidx bs.length + 60 := by rw [← hsc_def]; push_cast; ring
      sep_step -- i := i + 1
  · rw [ClSortedDiffInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_eq : i = as.length := by wr_omega
    rw [hi_eq, List.take_length] at hacc_eq
    subst acc
    sep_step -- return out

/-! ### 3. `clSortedUnion2`: deduplicating merge of two strictly increasing lists -/

/-- Merges two strictly increasing arrays `mem[pa .. pa + la - 1]` and `mem[pb .. pb + lb - 1]`
into `mem[pout ..]` without duplicates (`sortedMerge`), returning the output length in
`O(la + lb + 1)` time. -/
wram_def clSortedUnion2 (pa, la, pb, lb, pout) {
  i := 0
  j := 0
  out := 0
  m1 := i < la
  m2 := j < lb
  more := m1 + m2
  while more {
    if i == la {
      v := mem[pb + j]
      mem[pout + out] := v
      out := out + 1
      j := j + 1
    } else {
      if j == lb {
        v := mem[pa + i]
        mem[pout + out] := v
        out := out + 1
        i := i + 1
      } else {
        va := mem[pa + i]
        vb := mem[pb + j]
        if va < vb {
          mem[pout + out] := va
          out := out + 1
          i := i + 1
        } else {
          if vb < va {
            mem[pout + out] := vb
            out := out + 1
            j := j + 1
          } else {
            mem[pout + out] := va
            out := out + 1
            i := i + 1
            j := j + 1
          }
        }
      }
    }
    m1 := i < la
    m2 := j < lb
    more := m1 + m2
  }
  return out
}

def clSortedUnion2Spec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (as, bs, cap) args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pout : ℕ),
      ⌜args = [pa, as.length, pb, bs.length, pout] ∧
        as.length + bs.length ≤ cap ∧ cap + 16 < 2 ^ ws⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.block pout cap
  post := fun (as, bs, cap) args outLen =>
    ⨆ (pa : ℕ) (pb : ℕ) (pout : ℕ),
      let res := sortedMerge as bs
      ⌜args = [pa, as.length, pb, bs.length, pout] ∧ outLen = res.length⌝ *
      Assn.list pa as * Assn.list pb bs *
      Assn.list pout res * Assn.block (pout + res.length) (cap - res.length)

private irreducible_def ClSortedUnion2Inv (as bs : List ℕ) (i j more : ℕ) (acc : List ℕ) : Prop :=
  i ≤ as.length ∧ j ≤ bs.length ∧ more ≤ 2 ∧
  acc.length ≤ i + j ∧
  (more = 0 ↔ i = as.length ∧ j = bs.length) ∧
  acc ++ sortedMerge (as.drop i) (bs.drop j) = sortedMerge as bs

set_option maxHeartbeats 1200000 in
theorem clSortedUnion2_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clSortedUnion2) :
    Meets ws prog f ((clSortedUnion2Spec ws).withCost fun (as, bs, _) _ =>
      90 * (as.length + bs.length) + 80) := by
  sep_enter ⟨as, bs, cap⟩ with hcap hws
  sep_apply (show Assn.block pout cap = ⨆ initO : List ℕ, ⌜initO.length = cap⌝ * Assn.list pout initO from rfl)
  sep_words
  have hcap_end : cap > 0 → pout + cap ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pout) h)
  sep_apply (show Assn.block pout cap = Assn.list pout ([] : List ℕ) * Assn.block (pout + ([] : List ℕ).length) (cap - ([] : List ℕ).length) from by simp)
  sep_step -- i := 0
  sep_step -- j := 0
  sep_step -- out := 0
  sep_step -- m1 := 0 < la
  sep_step -- m2 := 0 < lb
  subst m1; subst m2
  have hm0_lt : (if 0 < as.length then 1 else 0) + (if 0 < bs.length then 1 else 0) < 2 ^ ws := by
    split_ifs <;> wr_omega
  sep_step -- more := m1 + m2
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pa, as.length, pb, bs.length, pout, st.1, st.2.1, st.2.2.2.2.2.1.length,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
      ClSortedUnion2Inv as bs st.1 st.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1,
      90 * (as.length + bs.length - (st.1 + st.2.1)) + 16,
      [Assn.list pa as, Assn.list pb bs,
       Assn.list pout st.2.2.2.2.2.1,
       Assn.block (pout + st.2.2.2.2.2.1.length) (cap - st.2.2.2.2.2.1.length)]⟩ : SInv))
    (fun st => as.length + bs.length - (st.1 + st.2.1))
    from (0, 0, if 0 < as.length then 1 else 0, if 0 < bs.length then 1 else 0,
          (if 0 < as.length then 1 else 0) + (if 0 < bs.length then 1 else 0), [], 0, 0, 0)
    with ⟨i, j, m1_0, m2_0, more, acc, v0, va0, vb0⟩
  · rw [ClSortedUnion2Inv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, hmore_le, hacc_le, hmore_iff, hmerge_eq⟩
    have hnot_done : ¬ (i = as.length ∧ j = bs.length) := by
      intro h; have := hmore_iff.mpr h; wr_omega
    have hrem_cap : 0 < cap - acc.length := by wr_omega
    have hpout_lt : pout + acc.length < 2 ^ ws := by have := hcap_end (by wr_omega); wr_omega
    have hacc1_lt : acc.length + 1 < 2 ^ ws := by wr_omega
    sep_step -- if i == la
    · have hj_lt : j < bs.length := by wr_omega
      have hpb_j : pb + j < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hj1_lt : j + 1 < 2 ^ ws := by wr_omega
      have hdrop_a : as.drop i = [] := List.drop_eq_nil_iff.mpr (by wr_omega)
      have hdrop_b : bs.drop j = bs[j]'hj_lt :: bs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      sep_apply (block_pop_one_cl (pout + acc.length) (cap - acc.length) hrem_cap)
      sep_step -- seq_assoc
      sep_step -- v := mem[pb + j]
      sep_step -- seq_assoc
      sep_step -- mem[pout + out] := v
      sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [bs[j]'hj_lt] =
        Assn.list pout (acc ++ [bs[j]'hj_lt]) from by rw [Assn.list_append])
      sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
        Assn.block (pout + (acc ++ [bs[j]'hj_lt]).length) (cap - (acc ++ [bs[j]'hj_lt]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- seq_assoc
      sep_step -- out := out + 1
      sep_step -- j := j + 1
      have hmerge_next : (acc ++ [bs[j]'hj_lt]) ++ sortedMerge (as.drop i) (bs.drop (j + 1)) = sortedMerge as bs := by
        rw [hdrop_a, sortedMerge_nil_left, List.append_assoc, List.singleton_append, ← hdrop_b,
          ← sortedMerge_nil_left (bs.drop j), ← hdrop_a, hmerge_eq]
      sep_step -- m1 := i < la
      sep_step -- m2 := j + 1 < lb
      subst m1; subst m2
      have hm_lt : (if i < as.length then 1 else 0) + (if j + 1 < bs.length then 1 else 0) < 2 ^ ws := by
        split_ifs <;> wr_omega
      have hinv' : ClSortedUnion2Inv as bs i (j + 1) ((if i < as.length then 1 else 0) + (if j + 1 < bs.length then 1 else 0))
          (acc ++ [bs[j]'hj_lt]) := by
        rw [ClSortedUnion2Inv_def]
        exact ⟨by wr_omega, by wr_omega, by split_ifs <;> wr_omega, by simp; wr_omega,
          more_zero_iff (by wr_omega) (by wr_omega), hmerge_next⟩
      sep_step -- more := m1 + m2
    · have hi_lt : i < as.length := by wr_omega
      have hpa_i : pa + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hi1_lt : i + 1 < 2 ^ ws := by wr_omega
      have hdrop_a : as.drop i = as[i]'hi_lt :: as.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      sep_step -- if j == lb
      · have hdrop_b : bs.drop j = [] := List.drop_eq_nil_iff.mpr (by wr_omega)
        sep_apply (block_pop_one_cl (pout + acc.length) (cap - acc.length) hrem_cap)
        sep_step -- seq_assoc
        sep_step -- v := mem[pa + i]
        sep_step -- seq_assoc
        sep_step -- mem[pout + out] := v
        sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [as[i]'hi_lt] =
          Assn.list pout (acc ++ [as[i]'hi_lt]) from by rw [Assn.list_append])
        sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
          Assn.block (pout + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by
          simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- seq_assoc
        sep_step -- out := out + 1
        sep_step -- i := i + 1
        have hmerge_next : (acc ++ [as[i]'hi_lt]) ++ sortedMerge (as.drop (i + 1)) (bs.drop j) = sortedMerge as bs := by
          rw [hdrop_b, sortedMerge_nil_right, List.append_assoc, List.singleton_append, ← hdrop_a,
            ← sortedMerge_nil_right (as.drop i), ← hdrop_b, hmerge_eq]
        sep_step -- m1 := i + 1 < la
        sep_step -- m2 := j < lb
        subst m1; subst m2
        have hm_lt : (if i + 1 < as.length then 1 else 0) + (if j < bs.length then 1 else 0) < 2 ^ ws := by
          split_ifs <;> wr_omega
        have hinv' : ClSortedUnion2Inv as bs (i + 1) j ((if i + 1 < as.length then 1 else 0) + (if j < bs.length then 1 else 0))
            (acc ++ [as[i]'hi_lt]) := by
          rw [ClSortedUnion2Inv_def]
          exact ⟨by wr_omega, by wr_omega, by split_ifs <;> wr_omega, by simp; wr_omega,
            more_zero_iff (by wr_omega) (by wr_omega), hmerge_next⟩
        sep_step -- more := m1 + m2
      · have hj_lt : j < bs.length := by wr_omega
        have hpb_j : pb + j < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
        have hj1_lt : j + 1 < 2 ^ ws := by wr_omega
        have hdrop_b : bs.drop j = bs[j]'hj_lt :: bs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
        sep_step -- seq_assoc
        sep_step -- va := mem[pa + i]
        sep_step -- seq_assoc
        sep_step -- vb := mem[pb + j]
        sep_apply (block_pop_one_cl (pout + acc.length) (cap - acc.length) hrem_cap)
        sep_step -- if va < vb
        · sep_step -- seq_assoc
          sep_step -- mem[pout + out] := va
          sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [as[i]'hi_lt] =
            Assn.list pout (acc ++ [as[i]'hi_lt]) from by rw [Assn.list_append])
          sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
            Assn.block (pout + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by
            simp [Nat.add_assoc, Nat.sub_sub])
          sep_step -- seq_assoc
          sep_step -- out := out + 1
          sep_step -- i := i + 1
          have hmerge_next : (acc ++ [as[i]'hi_lt]) ++ sortedMerge (as.drop (i + 1)) (bs.drop j) = sortedMerge as bs := by
            rw [← hmerge_eq, hdrop_a, hdrop_b, sortedMerge_cons_cons]
            simp only [hcond_3, ↓reduceIte, List.append_assoc, List.singleton_append]
          sep_step -- m1 := i + 1 < la
          sep_step -- m2 := j < lb
          subst m1; subst m2
          have hm_lt : (if i + 1 < as.length then 1 else 0) + (if j < bs.length then 1 else 0) < 2 ^ ws := by
            split_ifs <;> wr_omega
          have hinv' : ClSortedUnion2Inv as bs (i + 1) j ((if i + 1 < as.length then 1 else 0) + (if j < bs.length then 1 else 0))
              (acc ++ [as[i]'hi_lt]) := by
            rw [ClSortedUnion2Inv_def]
            exact ⟨by wr_omega, by wr_omega, by split_ifs <;> wr_omega, by simp; wr_omega,
              more_zero_iff (by wr_omega) (by wr_omega), hmerge_next⟩
          sep_step -- more := m1 + m2
        · sep_step -- if vb < va
          · sep_step -- seq_assoc
            sep_step -- mem[pout + out] := vb
            sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [bs[j]'hj_lt] =
              Assn.list pout (acc ++ [bs[j]'hj_lt]) from by rw [Assn.list_append])
            sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
              Assn.block (pout + (acc ++ [bs[j]'hj_lt]).length) (cap - (acc ++ [bs[j]'hj_lt]).length) from by
              simp [Nat.add_assoc, Nat.sub_sub])
            sep_step -- seq_assoc
            sep_step -- out := out + 1
            sep_step -- j := j + 1
            have hnot_lt : ¬ as[i]'hi_lt < bs[j]'hj_lt := by wr_omega
            have hmerge_next : (acc ++ [bs[j]'hj_lt]) ++ sortedMerge (as.drop i) (bs.drop (j + 1)) = sortedMerge as bs := by
              rw [← hmerge_eq, hdrop_a, hdrop_b, sortedMerge_cons_cons]
              simp only [hnot_lt, hcond_4, ↓reduceIte, List.append_assoc, List.singleton_append]
            sep_step -- m1 := i < la
            sep_step -- m2 := j + 1 < lb
            subst m1; subst m2
            have hm_lt : (if i < as.length then 1 else 0) + (if j + 1 < bs.length then 1 else 0) < 2 ^ ws := by
              split_ifs <;> wr_omega
            have hinv' : ClSortedUnion2Inv as bs i (j + 1) ((if i < as.length then 1 else 0) + (if j + 1 < bs.length then 1 else 0))
                (acc ++ [bs[j]'hj_lt]) := by
              rw [ClSortedUnion2Inv_def]
              exact ⟨by wr_omega, by wr_omega, by split_ifs <;> wr_omega, by simp; wr_omega,
                more_zero_iff (by wr_omega) (by wr_omega), hmerge_next⟩
            sep_step -- more := m1 + m2
          · sep_step -- seq_assoc
            sep_step -- mem[pout + out] := va
            sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [as[i]'hi_lt] =
              Assn.list pout (acc ++ [as[i]'hi_lt]) from by rw [Assn.list_append])
            sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
              Assn.block (pout + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by
              simp [Nat.add_assoc, Nat.sub_sub])
            sep_step -- seq_assoc
            sep_step -- out := out + 1
            sep_step -- seq_assoc
            sep_step -- i := i + 1
            sep_step -- j := j + 1
            have hnot_lt1 : ¬ as[i]'hi_lt < bs[j]'hj_lt := by wr_omega
            have hnot_lt2 : ¬ bs[j]'hj_lt < as[i]'hi_lt := by wr_omega
            have hmerge_next : (acc ++ [as[i]'hi_lt]) ++ sortedMerge (as.drop (i + 1)) (bs.drop (j + 1)) = sortedMerge as bs := by
              rw [← hmerge_eq, hdrop_a, hdrop_b, sortedMerge_cons_cons]
              simp only [hnot_lt1, hnot_lt2, ↓reduceIte, List.append_assoc, List.singleton_append]
            sep_step -- m1 := i + 1 < la
            sep_step -- m2 := j + 1 < lb
            subst m1; subst m2
            have hm_lt : (if i + 1 < as.length then 1 else 0) + (if j + 1 < bs.length then 1 else 0) < 2 ^ ws := by
              split_ifs <;> wr_omega
            have hinv' : ClSortedUnion2Inv as bs (i + 1) (j + 1) ((if i + 1 < as.length then 1 else 0) + (if j + 1 < bs.length then 1 else 0))
                (acc ++ [as[i]'hi_lt]) := by
              rw [ClSortedUnion2Inv_def]
              exact ⟨by wr_omega, by wr_omega, by split_ifs <;> wr_omega, by simp; wr_omega,
                more_zero_iff (by wr_omega) (by wr_omega), hmerge_next⟩
            sep_step -- more := m1 + m2
  · rw [ClSortedUnion2Inv_def] at hinv
    rcases hinv with ⟨_, _, _, _, hmore_iff, hmerge_eq⟩
    have ⟨hi_eq, hj_eq⟩ := hmore_iff.mp rfl
    rw [hi_eq, hj_eq, List.drop_length, List.drop_length, sortedMerge_nil_left, List.append_nil] at hmerge_eq
    subst acc
    sep_step -- return out
  · rw [ClSortedUnion2Inv_def]
    exact ⟨by wr_omega, by wr_omega, by split_ifs <;> wr_omega, by simp,
      more_zero_iff (by wr_omega) (by wr_omega), by simp⟩

/-! ### 4. `clListLexLe`: lexicographic comparison of two lists -/

/-- Returns `1` iff `mem[pa .. pa + la - 1] ≤_lex mem[pb .. pb + lb - 1]`, else `0`
(`O(la + lb + 1)`). -/
wram_def clListLexLe (pa, la, pb, lb) {
  i := 0
  while i < la {
    if i == lb {
      return 0
    }
    va := mem[pa + i]
    vb := mem[pb + i]
    if va < vb {
      return 1
    }
    if vb < va {
      return 0
    }
    i := i + 1
  }
  return 1
}

def clListLexLeSpec (ws : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (as, bs) args =>
    ⨆ (pa : ℕ) (pb : ℕ),
      ⌜args = [pa, as.length, pb, bs.length] ∧ as.length + 2 < 2 ^ ws ∧ bs.length + 2 < 2 ^ ws⌝ *
      Assn.list pa as * Assn.list pb bs
  post := fun (as, bs) args r =>
    ⨆ (pa : ℕ) (pb : ℕ),
      ⌜args = [pa, as.length, pb, bs.length] ∧
        r = if (as = bs ∨ List.Lex (· < ·) as bs) then 1 else 0⌝ *
      Assn.list pa as * Assn.list pb bs

private irreducible_def ClListLexLeInv (as bs : List ℕ) (i : ℕ) : Prop :=
  i ≤ as.length ∧ i ≤ bs.length ∧ ∀ j < i, as.getD j 0 = bs.getD j 0

theorem clListLexLe_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clListLexLe) :
    Meets ws prog f ((clListLexLeSpec ws).withCost fun (as, bs) _ =>
      55 * min as.length bs.length + 50) := by
  sep_enter ⟨as, bs⟩ with hla hlb
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pa, as.length, pb, bs.length, st.1, st.2.1, st.2.2],
      ClListLexLeInv as bs st.1,
      55 * (min as.length bs.length - st.1) + 25,
      [Assn.list pa as, Assn.list pb bs]⟩ : SInv))
    (fun st => as.length - st.1)
    from (0, 0, 0)
    with ⟨i, va0, vb0⟩
  · rw [ClListLexLeInv_def] at hinv
    rcases hinv with ⟨hi_a_le, hi_b_le, hpre⟩
    have hi_a : i < as.length := by wr_omega
    sep_step -- if i == lb
    · have hfalse : ¬ (as = bs ∨ List.Lex (· < ·) as bs) := by
        rw [listLexLe_iff_common_prefix]
        rintro (⟨k, hka, hkb, _, hltk⟩ | ⟨_, hle⟩)
        · have := hpre k (by wr_omega); wr_omega
        · wr_omega
      have hret : (0 : ℕ) = if (as = bs ∨ List.Lex (· < ·) as bs) then 1 else 0 := by simp only [hfalse, ↓reduceIte]
      sep_step -- return 0
    · sep_step -- skip
      have hi_b : i < bs.length := by wr_omega
      have hpa_i : pa + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hpb_i : pb + i < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hi1_lt : i + 1 < 2 ^ ws := by wr_omega
      have hget_a : as.getD i 0 = as[i]'hi_a := List.getD_eq_getElem _ 0 hi_a
      have hget_b : bs.getD i 0 = bs[i]'hi_b := List.getD_eq_getElem _ 0 hi_b
      sep_step -- va := mem[pa + i]
      sep_step -- vb := mem[pb + i]
      sep_step -- if va < vb
      · have htrue : as = bs ∨ List.Lex (· < ·) as bs :=
          (listLexLe_iff_common_prefix as bs).mpr (Or.inl ⟨i, hi_a, hi_b, hpre, by rw [hget_a, hget_b]; exact hcond_2⟩)
        have hret : (1 : ℕ) = if (as = bs ∨ List.Lex (· < ·) as bs) then 1 else 0 := by simp only [htrue, ↓reduceIte]
        sep_step -- return 1
      · sep_step -- skip
        sep_step -- if vb < va
        · have hfalse : ¬ (as = bs ∨ List.Lex (· < ·) as bs) := by
            rw [listLexLe_iff_common_prefix]
            rintro (⟨k, _, _, hpk, hltk⟩ | ⟨hpm, _⟩)
            · rcases lt_trichotomy k i with hki | rfl | hik
              · have := hpre k hki; wr_omega
              · rw [hget_a, hget_b] at hltk; wr_omega
              · have := hpk i hik; rw [hget_a, hget_b] at this; wr_omega
            · have := hpm i (by wr_omega); rw [hget_a, hget_b] at this; wr_omega
          have hret : (0 : ℕ) = if (as = bs ∨ List.Lex (· < ·) as bs) then 1 else 0 := by simp only [hfalse, ↓reduceIte]
          sep_step -- return 0
        · sep_step -- skip
          have heq_i : as.getD i 0 = bs.getD i 0 := by rw [hget_a, hget_b]; wr_omega
          have hinv' : ClListLexLeInv as bs (i + 1) := by
            rw [ClListLexLeInv_def]
            refine ⟨by wr_omega, by wr_omega, fun j hj => ?_⟩
            by_cases hji : j = i
            · subst hji; exact heq_i
            · exact hpre j (by wr_omega)
          sep_step -- i := i + 1
  · rw [ClListLexLeInv_def] at hinv
    rcases hinv with ⟨hi_a_le, hi_b_le, hpre⟩
    have hi_eq : i = as.length := by wr_omega
    have htrue : as = bs ∨ List.Lex (· < ·) as bs :=
      (listLexLe_iff_common_prefix as bs).mpr (Or.inr ⟨fun j hj => hpre j (by wr_omega), by wr_omega⟩)
    have hret : (1 : ℕ) = if (as = bs ∨ List.Lex (· < ·) as bs) then 1 else 0 := by simp only [htrue, ↓reduceIte]
    sep_step -- return 1

/-! ### 5. `clCandLe`: decides `candLe X q₁ q₂` -/

/-- Scratch words needed by `clCandLe`: `2 * M` words holding `y1` and `y2`. -/
def clCandLeScrWords (M : ℕ) : ℕ := 2 * M

/-- Decides `candLe X q₁ q₂` on two flat closure-automaton entries (`O(M * (lx + 1) + 1)`). -/
wram_def clCandLe (diffP lexP : ℕ) (p1, p2, M, px, lx, pscr) {
  d1 := mem[p1]
  d2 := mem[p2]
  if d1 < d2 {
    return 1
  }
  if d2 < d1 {
    return 0
  }
  k1 := mem[p1 + 1]
  k2 := mem[p2 + 1]
  pv1 := p1 + 2
  pv2 := p2 + 2
  py1 := pscr
  py2 := pscr + M
  ly1 := diffP(pv1, k1, px, lx, py1)
  ly2 := diffP(pv2, k2, px, lx, py2)
  res := lexP(py1, ly1, py2, ly2)
  return res
}

noncomputable def clCandLeSpec (ws : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × (ℕ × FinGraph) × (ℕ × FinGraph)) where
  pre := fun (c, ell, X, q1, q2) args =>
    ⨆ (p1 : ℕ) (p2 : ℕ) (px : ℕ) (pscr : ℕ),
      let M := clMaxVerts c ell
      ⌜args = [p1, p2, M, px, X.card, pscr] ∧
        X.card ≤ ell + 1 ∧ ClEntryValid c ell X q1 ∧ ClEntryValid c ell X q2 ∧
        2 * M + X.card + 32 < 2 ^ ws⌝ *
      Assn.list p1 (encodeClEntry c ell q1) *
      Assn.list p2 (encodeClEntry c ell q2) *
      Assn.list px (X.sort (· ≤ ·)) *
      Assn.block pscr (clCandLeScrWords M)
  post := fun (c, ell, X, q1, q2) args r =>
    ⨆ (p1 : ℕ) (p2 : ℕ) (px : ℕ) (pscr : ℕ),
      let M := clMaxVerts c ell
      ⌜args = [p1, p2, M, px, X.card, pscr] ∧
        r = if candLe X q1 q2 then 1 else 0⌝ *
      Assn.list p1 (encodeClEntry c ell q1) *
      Assn.list p2 (encodeClEntry c ell q2) *
      Assn.list px (X.sort (· ≤ ·)) *
      Assn.block pscr (clCandLeScrWords M)

theorem clCandLe_meets {ws : ℕ} {prog : Program} {f diffP lexP : ℕ}
    {Tdiff Tlex : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clCandLe diffP lexP))
    (hdiff : Meets ws prog diffP ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => Tdiff as.length bs.length))
    (hlex : Meets ws prog lexP ((clListLexLeSpec ws).withCost fun (as, bs) _ => Tlex as.length bs.length))
    (hdiff_mono : ∀ a1 a2 b, a1 ≤ a2 → Tdiff a1 b ≤ Tdiff a2 b)
    (hlex_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tlex a1 b1 ≤ Tlex a2 b2) :
    Meets ws prog f ((clCandLeSpec ws).withCost fun (c, ell, X, _, _) _ =>
      let M := clMaxVerts c ell
      2 * Tdiff M X.card + Tlex M M + 90) := by
  sep_enter ⟨c, ell, X, q1, q2⟩ with hX hv1 hv2 hws
  sep_apply (show Assn.block pscr (clCandLeScrWords (clMaxVerts c ell)) =
    ⨆ initS : List ℕ, ⌜initS.length = clCandLeScrWords (clMaxVerts c ell)⌝ * Assn.list pscr initS from rfl)
  sep_words
  let M := clMaxVerts c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hcard1 : q1.2.verts.card ≤ M := clEntryValid_card_le hX hv1
  have hcard2 : q2.2.verts.card ≤ M := clEntryValid_card_le hX hv2
  have hlen1 : (encodeClEntry c ell q1).length = clEntryWords c ell := encodeClEntry_length hcard1
  have hlen2 : (encodeClEntry c ell q2).length = clEntryWords c ell := encodeClEntry_length hcard2
  have hp1_end : p1 + clEntryWords c ell ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen1]; exact clEntryWords_pos c ell)); wr_omega
  have hp2_end : p2 + clEntryWords c ell ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hlen2]; exact clEntryWords_pos c ell)); wr_omega
  have hscr_end : pscr + 2 * M ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by unfold clCandLeScrWords at h; wr_omega))
    unfold clCandLeScrWords at h; wr_omega
  have hlen1_gt : 1 < (encodeClEntry c ell q1).length := by
    rw [hlen1]; unfold clEntryWords; dsimp only; wr_omega
  have hlen2_gt : 1 < (encodeClEntry c ell q2).length := by
    rw [hlen2]; unfold clEntryWords; dsimp only; wr_omega
  sep_apply (Assn.list_le_block (a := pscr) h)
  have hp1_1 : p1 + 1 < 2 ^ ws := by unfold clEntryWords at hp1_end; dsimp only at hp1_end; wr_omega
  have hp2_1 : p2 + 1 < 2 ^ ws := by unfold clEntryWords at hp2_end; dsimp only at hp2_end; wr_omega
  have hp1_2 : p1 + 2 < 2 ^ ws := by unfold clEntryWords at hp1_end; dsimp only at hp1_end; wr_omega
  have hp2_2 : p2 + 2 < 2 ^ ws := by unfold clEntryWords at hp2_end; dsimp only at hp2_end; wr_omega
  have hpscr_M : pscr + M < 2 ^ ws := by wr_omega
  sep_step -- d1 := mem[p1]
  sep_step -- d2 := mem[p2]
  have hd1' : d1 = q1.1 := by rw [hd1]; unfold encodeClEntry; simp
  have hd2' : d2 = q2.1 := by rw [hd2]; unfold encodeClEntry; simp
  subst hd1'; subst hd2'
  sep_step -- if d1 < d2
  · have hret : (1 : ℕ) = if candLe X q1 q2 then 1 else 0 := by
      have htrue : candLe X q1 q2 := Or.inl hcond
      simp only [htrue, ↓reduceIte]
    sep_step -- return 1
  · sep_step -- skip
    sep_step -- if d2 < d1
    · have hret : (0 : ℕ) = if candLe X q1 q2 then 1 else 0 := by
        have hfalse : ¬ candLe X q1 q2 := by unfold candLe; wr_omega
        simp only [hfalse, ↓reduceIte]
      sep_step -- return 0
    · sep_step -- skip
      have hd_eq : q1.1 = q2.1 := by wr_omega
      sep_step -- k1 := mem[p1 + 1]
      sep_step -- k2 := mem[p2 + 1]
      have hk1' : k1 = q1.2.verts.card := by rw [hk1]; unfold encodeClEntry; simp
      have hk2' : k2 = q2.2.verts.card := by rw [hk2]; unfold encodeClEntry; simp
      subst hk1'; subst hk2'
      sep_step -- pv1 := p1 + 2
      sep_step -- pv2 := p2 + 2
      sep_step -- py1 := pscr
      sep_step -- py2 := pscr + M
      sep_apply (assn_encodeClEntry_split p1 hcard1)
      sep_apply (assn_encodeClEntry_split p2 hcard2)
      sep_apply (show Assn.block pscr (clCandLeScrWords M) = Assn.block pscr M * Assn.block (pscr + M) M from by
        unfold clCandLeScrWords; rw [show 2 * M = M + M by wr_omega, Assn.block_add])
      have hlen_x : (X.sort (· ≤ ·)).length = X.card := Finset.length_sort _
      have hlen_v1 : (q1.2.verts.sort (· ≤ ·)).length = q1.2.verts.card := Finset.length_sort _
      have hlen_v2 : (q2.2.verts.sort (· ≤ ·)).length = q2.2.verts.card := Finset.length_sort _
      sep_step from (q1.2.verts.sort (· ≤ ·), X.sort (· ≤ ·), M) -- ly1 := diffP(...)
      sep_step from (q2.2.verts.sort (· ≤ ·), X.sort (· ≤ ·), M) -- ly2 := diffP(...)
      wr_set y1 := (q1.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))
      wr_set y2 := (q2.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))
      have hy1_eq : y1 = (q1.2.verts \ X).sort (· ≤ ·) := by
        simp only [y1]; rw [finset_sdiff_sort_eq_filter]; congr 1; ext a; simp
      have hy2_eq : y2 = (q2.2.verts \ X).sort (· ≤ ·) := by
        simp only [y2]; rw [finset_sdiff_sort_eq_filter]; congr 1; ext a; simp
      have hy1_le : y1.length ≤ M := by
        rw [hy1_eq, Finset.length_sort]; exact le_trans (Finset.card_le_card Finset.sdiff_subset) hcard1
      have hy2_le : y2.length ≤ M := by
        rw [hy2_eq, Finset.length_sort]; exact le_trans (Finset.card_le_card Finset.sdiff_subset) hcard2
      sep_step from (y1, y2) -- res := lexP(...)
      sep_apply (Assn.list_le_block (a := pscr) (show y1.length = y1.length from rfl))
      sep_apply (Assn.list_le_block (a := pscr + M) (show y2.length = y2.length from rfl))
      sep_apply (show Assn.block pscr y1.length * Assn.block (pscr + y1.length) (M - y1.length) = Assn.block pscr M from by
        rw [← Assn.block_add, Nat.add_sub_cancel' hy1_le])
      sep_apply (show Assn.block (pscr + M) y2.length * Assn.block (pscr + M + y2.length) (M - y2.length) = Assn.block (pscr + M) M from by
        rw [← Assn.block_add, Nat.add_sub_cancel' hy2_le])
      sep_apply (show Assn.block pscr M * Assn.block (pscr + M) M = Assn.block pscr (clCandLeScrWords M) from by
        unfold clCandLeScrWords; rw [show 2 * M = M + M by wr_omega, Assn.block_add])
      sep_apply (assn_encodeClEntry_split p1 hcard1).symm
      sep_apply (assn_encodeClEntry_split p2 hcard2).symm
      have hiff : (y1 = y2 ∨ List.Lex (· < ·) y1 y2) ↔ candLe X q1 q2 := by
        rw [hy1_eq, hy2_eq]
        unfold candLe finsetLexLe finsetLexLt
        have hsort_inj : (q1.2.verts \ X).sort (· ≤ ·) = (q2.2.verts \ X).sort (· ≤ ·) ↔
            q1.2.verts \ X = q2.2.verts \ X := by
          constructor
          · intro h; ext u; rw [← Finset.mem_sort (· ≤ ·), h, Finset.mem_sort (· ≤ ·)]
          · intro h; rw [h]
        simp [hd_eq, hsort_inj]
      have hret : (if (y1 = y2 ∨ List.Lex (· < ·) y1 y2) then 1 else 0) = if candLe X q1 q2 then 1 else 0 :=
        if_congr hiff rfl rfl
      have hd1z : (Tdiff (q1.2.verts.sort (· ≤ ·)).length (X.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M X.card :=
        Nat.cast_le.mpr (by rw [hlen_v1, hlen_x]; exact hdiff_mono _ _ _ hcard1)
      have hd2z : (Tdiff (q2.2.verts.sort (· ≤ ·)).length (X.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M X.card :=
        Nat.cast_le.mpr (by rw [hlen_v2, hlen_x]; exact hdiff_mono _ _ _ hcard2)
      have hlz : (Tlex y1.length y2.length : ℤ) ≤ Tlex M M :=
        Nat.cast_le.mpr (hlex_mono _ _ _ _ hy1_le hy2_le)
      sep_step -- return res
      dsimp only [M] at hd1z hd2z hlz
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      wr_linarith

/-! ### 6. `clBuildPos`, `clCheckNodup`, `clCheckIsoRow`, `clCheckIsoPerm`, `clFixBndIso` -/

/-- Builds `pos[0 .. lx + ly - 1]` where `pos[a] = vs.idxOf ((xs ++ ys)[a])` (`O((lx + ly) * (kv + 1) + 1)`). -/
wram_def clBuildPos (idxOfP : ℕ) (pv, kv, px, lx, py, ly, ppos) {
  tot := lx + ly
  i := 0
  while i < tot {
    if i < lx {
      u := mem[px + i]
    } else {
      u := mem[py + (i - lx)]
    }
    p := idxOfP(pv, kv, u)
    mem[ppos + i] := p
    i := i + 1
  }
  return 0
}

def clBuildPosSpec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (vs, xs, ys) args =>
    ⨆ (pv : ℕ) (px : ℕ) (py : ℕ) (ppos : ℕ),
      ⌜args = [pv, vs.length, px, xs.length, py, ys.length, ppos] ∧
        vs.length + xs.length + ys.length + 16 < 2 ^ ws⌝ *
      Assn.list pv vs * Assn.list px xs * Assn.list py ys *
      Assn.block ppos (xs.length + ys.length)
  post := fun (vs, xs, ys) args _ =>
    ⨆ (pv : ℕ) (px : ℕ) (py : ℕ) (ppos : ℕ),
      ⌜args = [pv, vs.length, px, xs.length, py, ys.length, ppos]⌝ *
      Assn.list pv vs * Assn.list px xs * Assn.list py ys *
      Assn.list ppos ((xs ++ ys).map fun u => vs.idxOf u)

private irreducible_def ClBuildPosInv (vs xs ys : List ℕ) (i : ℕ) (acc : List ℕ) : Prop :=
  i ≤ xs.length + ys.length ∧ acc = ((xs ++ ys).take i).map (fun u => vs.idxOf u)

theorem clBuildPos_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clBuildPos idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Tidx as.length)) :
    Meets ws prog f ((clBuildPosSpec ws).withCost fun (vs, xs, ys) _ =>
      (xs.length + ys.length) * (Tidx vs.length + 65) + 45) := by
  sep_enter ⟨vs, xs, ys⟩ with hws
  sep_apply (show Assn.block ppos (xs.length + ys.length) =
    ⨆ initP : List ℕ, ⌜initP.length = xs.length + ys.length⌝ * Assn.list ppos initP from rfl)
  sep_words
  have hpos_end : 0 < xs.length + ys.length → ppos + (xs.length + ys.length) ≤ 2 ^ ws := fun hp => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := ppos) h)
  sep_apply (show Assn.block ppos (xs.length + ys.length) =
    Assn.list ppos ([] : List ℕ) * Assn.block (ppos + ([] : List ℕ).length) (xs.length + ys.length - ([] : List ℕ).length) from by simp)
  sep_step -- tot := lx + ly
  sep_step -- i := 0
  generalize hsc_def : Tidx vs.length + 65 = stepC
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pv, vs.length, px, xs.length, py, ys.length, ppos, xs.length + ys.length, st.1, st.2.2.1, st.2.2.2],
      ClBuildPosInv vs xs ys st.1 st.2.1,
      (xs.length + ys.length - st.1) * stepC + 12,
      [Assn.list pv vs, Assn.list px xs, Assn.list py ys,
       Assn.list ppos st.2.1, Assn.block (ppos + st.2.1.length) (xs.length + ys.length - st.2.1.length)]⟩ : SInv))
    (fun st => xs.length + ys.length - st.1)
    from (0, [], 0, 0)
    with ⟨i, acc, u0, p0⟩
  · rw [ClBuildPosInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_lt : i < xs.length + ys.length := by wr_omega
    have hacc_len : acc.length = i := by rw [hacc_eq]; simp; wr_omega
    have hppos_i : ppos + i < 2 ^ ws := by have := hpos_end (by wr_omega); wr_omega
    have hi1_lt : i + 1 < 2 ^ ws := by wr_omega
    have htake : (xs ++ ys).take (i + 1) = (xs ++ ys).take i ++ [(xs ++ ys)[i]'(by simp; wr_omega)] :=
      List.take_succ_eq_append_getElem (by simp; wr_omega)
    have hsc_eq : (stepC : ℤ) = Tidx vs.length + 65 := by rw [← hsc_def]; push_cast; ring
    sep_step -- if i < lx
    · have hpx_i : px + i < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hget : xs[i]'hcond_1 = (xs ++ ys)[i]'(by simp; wr_omega) := (List.getElem_append_left hcond_1).symm
      sep_step -- u := mem[px + i]
      sep_step from (vs, xs[i]'hcond_1) -- p := idxOfP(...)
      subst p
      sep_apply (block_pop_one_cl (ppos + acc.length) (xs.length + ys.length - acc.length) (by wr_omega))
      sep_step -- mem[ppos + i] := p
      sep_apply (show Assn.list ppos acc * Assn.list (ppos + acc.length) [vs.idxOf (xs[i]'hcond_1)] =
        Assn.list ppos (acc ++ [vs.idxOf (xs[i]'hcond_1)]) from by rw [Assn.list_append])
      sep_apply (show Assn.block (ppos + acc.length + 1) (xs.length + ys.length - acc.length - 1) =
        Assn.block (ppos + (acc ++ [vs.idxOf (xs[i]'hcond_1)]).length)
          (xs.length + ys.length - (acc ++ [vs.idxOf (xs[i]'hcond_1)]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      have hinv' : ClBuildPosInv vs xs ys (i + 1) (acc ++ [vs.idxOf (xs[i]'hcond_1)]) := by
        rw [ClBuildPosInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [htake, List.map_append, ← hacc_eq, hget]; simp
      sep_step -- i := i + 1
    · have hj_lt : i - xs.length < ys.length := by wr_omega
      have hpy_j : py + (i - xs.length) < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hget : ys[i - xs.length]'hj_lt = (xs ++ ys)[i]'(by simp; wr_omega) := (List.getElem_append_right (by wr_omega)).symm
      sep_step -- u := mem[py + (i - lx)]
      sep_step from (vs, ys[i - xs.length]'hj_lt) -- p := idxOfP(...)
      subst p
      sep_apply (block_pop_one_cl (ppos + acc.length) (xs.length + ys.length - acc.length) (by wr_omega))
      sep_step -- mem[ppos + i] := p
      sep_apply (show Assn.list ppos acc * Assn.list (ppos + acc.length) [vs.idxOf (ys[i - xs.length]'hj_lt)] =
        Assn.list ppos (acc ++ [vs.idxOf (ys[i - xs.length]'hj_lt)]) from by rw [Assn.list_append])
      sep_apply (show Assn.block (ppos + acc.length + 1) (xs.length + ys.length - acc.length - 1) =
        Assn.block (ppos + (acc ++ [vs.idxOf (ys[i - xs.length]'hj_lt)]).length)
          (xs.length + ys.length - (acc ++ [vs.idxOf (ys[i - xs.length]'hj_lt)]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      have hinv' : ClBuildPosInv vs xs ys (i + 1) (acc ++ [vs.idxOf (ys[i - xs.length]'hj_lt)]) := by
        rw [ClBuildPosInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [htake, List.map_append, ← hacc_eq, hget]; simp
      sep_step -- i := i + 1
  · rw [ClBuildPosInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_eq : i = xs.length + ys.length := by wr_omega
    rw [hi_eq, show xs.length + ys.length = (xs ++ ys).length by simp, List.take_length] at hacc_eq
    subst acc
    sep_apply (show Assn.block (ppos + ((xs ++ ys).map fun u => vs.idxOf u).length)
      (xs.length + ys.length - ((xs ++ ys).map fun u => vs.idxOf u).length) = 1 from by
      rw [List.length_map, List.length_append, Nat.sub_self, block_zero_cl])
    sep_step -- return 0

/-- Checks whether `mem[ppi .. ppi + r - 1]` has no duplicate elements (`O(r^2 + 1)`). -/
wram_def clCheckNodup (idxOfP : ℕ) (ppi, r) {
  i := 0
  while i < r {
    v := mem[ppi + i]
    idx := idxOfP(ppi, i, v)
    if idx < i {
      return 0
    }
    i := i + 1
  }
  return 1
}

def clCheckNodupSpec (ws : ℕ) : Spec (List ℕ) where
  pre := fun xs args =>
    ⨆ ppi : ℕ, ⌜args = [ppi, xs.length] ∧ xs.length + 2 < 2 ^ ws⌝ * Assn.list ppi xs
  post := fun xs args r =>
    ⨆ ppi : ℕ, ⌜args = [ppi, xs.length] ∧ r = if xs.Nodup then 1 else 0⌝ * Assn.list ppi xs

theorem clCheckNodup_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clCheckNodup idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Tidx as.length))
    (hidx_mono : ∀ a b, a ≤ b → Tidx a ≤ Tidx b) :
    Meets ws prog f ((clCheckNodupSpec ws).withCost fun xs _ =>
      xs.length * (Tidx xs.length + 50) + 35) := by
  sep_enter xs with hlen_lt
  sep_words
  sep_step -- i := 0
  generalize hsc_def : Tidx xs.length + 50 = stepC
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[ppi, xs.length, st.1, st.2.1, st.2.2],
      st.1 ≤ xs.length ∧ (xs.take st.1).Nodup,
      (xs.length - st.1) * stepC + 12,
      [Assn.list ppi xs]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, 0, 0)
    with ⟨i, v0, idx0⟩
  · have hi_lt : i < xs.length := by wr_omega
    have hppi_i : ppi + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_lt : i + 1 < 2 ^ ws := by wr_omega
    have hsplit : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
    have htake_len : (xs.take i).length = i := List.length_take_of_le (by wr_omega)
    have htake_ws : (xs.take i).length + 2 < 2 ^ ws := by wr_omega
    sep_step -- v := mem[ppi + i]
    sep_apply (show Assn.list ppi xs = Assn.list ppi (xs.take i) * Assn.list (ppi + i) (xs.drop i) from by
      conv_lhs => rw [hsplit, Assn.list_append, htake_len])
    sep_step from (xs.take i, xs[i]'hi_lt) -- idx := idxOfP(ppi, i, v)
    sep_apply (show Assn.list ppi (xs.take i) * Assn.list (ppi + i) (xs.drop i) = Assn.list ppi xs from by
      conv_rhs => rw [hsplit, Assn.list_append, htake_len])
    have htake_succ : xs.take (i + 1) = xs.take i ++ [xs[i]'hi_lt] :=
      List.take_succ_eq_append_getElem hi_lt
    have hTle : (Tidx (xs.take i).length : ℤ) ≤ Tidx xs.length := Nat.cast_le.mpr (hidx_mono _ _ (by wr_omega))
    have hsc_eq : (stepC : ℤ) = Tidx xs.length + 50 := by rw [← hsc_def]; push_cast; ring
    have hmul : ((xs.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((xs.length : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) := by ring
    have hrem_nn : (0 : ℤ) ≤ ((xs.length : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) := by
      have : (0 : ℤ) ≤ (xs.length : ℤ) - ((i : ℤ) + 1) := by wr_omega
      positivity
    sep_step -- if idx < i
    · have hmem_pre : xs[i]'hi_lt ∈ xs.take i :=
        List.idxOf_lt_length_iff.mp (by rw [htake_len, ← hidx_1]; exact hcond_1)
      have hnot_nd : ¬ xs.Nodup := by
        intro hnd
        have hnd_s : (xs.take (i + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
        rw [htake_succ, List.nodup_append] at hnd_s
        exact hnd_s.2.2 _ hmem_pre _ (List.mem_singleton_self _) rfl
      have hret : (0 : ℕ) = if xs.Nodup then 1 else 0 := by simp only [hnot_nd, ↓reduceIte]
      sep_step -- return 0
    · sep_step -- skip
      have hnot_pre : xs[i]'hi_lt ∉ xs.take i := by
        intro hmem; have := List.idxOf_lt_length_iff.mpr hmem; rw [htake_len, ← hidx_1] at this; wr_omega
      have hnd_next : (xs.take (i + 1)).Nodup := by
        rw [htake_succ, List.nodup_append]
        exact ⟨hinv_1, by simp, fun a ha b hb heq => by rw [List.mem_singleton.mp hb] at heq; exact hnot_pre (heq ▸ ha)⟩
      sep_step -- i := i + 1
  · have hi_eq : i = xs.length := by wr_omega
    rw [hi_eq, List.take_length] at hinv_1
    have hret : (1 : ℕ) = if xs.Nodup then 1 else 0 := by simp only [hinv_1, ↓reduceIte]
    sep_step -- return 1

/-- Checks row `a` of adjacency preservation for `π` (`∀ b < k`, `adj1[pos1[a], pos1[b]] = adj2[pos2[ma], pos2[map b]]`). -/
wram_def clCheckIsoRow (padj1, padj2, M, ppos1, ppos2, lx, ppi, k, a, ma) {
  u1 := mem[ppos1 + a]
  u2 := mem[ppos2 + ma]
  row1 := padj1 + u1 * M
  row2 := padj2 + u2 * M
  b := 0
  while b < k {
    v1 := mem[ppos1 + b]
    if b < lx {
      mb := b
    } else {
      pb_v := mem[ppi + (b - lx)]
      mb := lx + pb_v
    }
    v2 := mem[ppos2 + mb]
    e1 := mem[row1 + v1]
    e2 := mem[row2 + v2]
    if e1 == e2 {
      b := b + 1
    } else {
      return 0
    }
  }
  return 1
}

noncomputable def clCheckIsoRowSpec (ws : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × FinGraph × FinGraph × List ℕ × ℕ) where
  pre := fun (c, ell, X, H1, H2, π, a) args =>
    ⨆ (padj1 : ℕ) (padj2 : ℕ) (ppos1 : ℕ) (ppos2 : ℕ) (ppi : ℕ),
      let M := clMaxVerts c ell
      let xList := X.sort (· ≤ ·)
      let y1 := (H1.verts \ X).sort (· ≤ ·)
      let y2 := (H2.verts \ X).sort (· ≤ ·)
      let pos1 := (xList ++ y1).map fun u => (H1.verts.sort (· ≤ ·)).idxOf u
      let pos2 := (xList ++ y2).map fun u => (H2.verts.sort (· ≤ ·)).idxOf u
      let ma := if a < X.card then a else X.card + π.getD (a - X.card) 0
      ⌜args = [padj1, padj2, M, ppos1, ppos2, X.card, ppi, H1.verts.card, a, ma] ∧
        X.card ≤ ell + 1 ∧ ClEntryValid c ell X (0, H1) ∧ ClEntryValid c ell X (0, H2) ∧
        H1.verts.card = H2.verts.card ∧ a < H1.verts.card ∧
        OdoValid π (List.replicate y1.length y1.length) ∧
        M * M + 32 < 2 ^ ws⌝ *
      Assn.list padj1 (encodeClAdj M H1) *
      Assn.list padj2 (encodeClAdj M H2) *
      Assn.list ppos1 pos1 *
      Assn.list ppos2 pos2 *
      Assn.list ppi π
  post := fun (c, ell, X, H1, H2, π, a) args r =>
    ⨆ (padj1 : ℕ) (padj2 : ℕ) (ppos1 : ℕ) (ppos2 : ℕ) (ppi : ℕ),
      let M := clMaxVerts c ell
      let xList := X.sort (· ≤ ·)
      let y1 := (H1.verts \ X).sort (· ≤ ·)
      let y2 := (H2.verts \ X).sort (· ≤ ·)
      let pos1 := (xList ++ y1).map fun u => (H1.verts.sort (· ≤ ·)).idxOf u
      let pos2 := (xList ++ y2).map fun u => (H2.verts.sort (· ≤ ·)).idxOf u
      let ma := if a < X.card then a else X.card + π.getD (a - X.card) 0
      ⌜args = [padj1, padj2, M, ppos1, ppos2, X.card, ppi, H1.verts.card, a, ma] ∧
        r = if (∀ b < H1.verts.card,
          H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
          H2.toSimpleGraph.Adj
            ((xList ++ y2).getD ma 0)
            ((xList ++ y2).getD (if b < X.card then b else X.card + π.getD (b - X.card) 0) 0))
        then 1 else 0⌝ *
      Assn.list padj1 (encodeClAdj M H1) *
      Assn.list padj2 (encodeClAdj M H2) *
      Assn.list ppos1 pos1 *
      Assn.list ppos2 pos2 *
      Assn.list ppi π

private lemma pos_idx_lt_and_getElem {X : Finset ℕ} {H : FinGraph} (hb : X ⊆ H.verts) {a : ℕ}
    (ha : a < H.verts.card) :
    let xList := X.sort (· ≤ ·)
    let y := (H.verts \ X).sort (· ≤ ·)
    let pos := (xList ++ y).map fun u => (H.verts.sort (· ≤ ·)).idxOf u
    pos.length = H.verts.card ∧
    pos.getD a 0 < H.verts.card ∧
    (H.verts.sort (· ≤ ·)).getD (pos.getD a 0) 0 = (xList ++ y).getD a 0 := by
  intro xList y pos
  have hxy_len : (xList ++ y).length = H.verts.card := by
    simp only [xList, y, List.length_append, Finset.length_sort]
    have := Finset.card_sdiff_add_card_eq_card hb; wr_omega
  have hpos_len : pos.length = H.verts.card := by
    simp only [pos, List.length_map, hxy_len]
  have hmem_u : (xList ++ y).getD a 0 ∈ H.verts.sort (· ≤ ·) := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), Finset.mem_sort]
    have hm := List.getElem_mem (l := xList ++ y) (n := a) (by wr_omega)
    rcases List.mem_append.mp hm with h1 | h2
    · exact hb ((Finset.mem_sort _).mp h1)
    · exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp h2)).1
  have hpos_get : pos.getD a 0 = (H.verts.sort (· ≤ ·)).idxOf ((xList ++ y).getD a 0) := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]
    simp only [pos, List.getElem_map]
  have hidx_lt : (H.verts.sort (· ≤ ·)).idxOf ((xList ++ y).getD a 0) < (H.verts.sort (· ≤ ·)).length :=
    List.idxOf_lt_length_iff.mpr hmem_u
  have hsort_len : (H.verts.sort (· ≤ ·)).length = H.verts.card := Finset.length_sort _
  refine ⟨hpos_len, by wr_omega, ?_⟩
  rw [hpos_get, List.getD_eq_getElem _ 0 hidx_lt]
  exact List.getElem_idxOf hidx_lt

private irreducible_def ClCheckIsoRowInv (X : Finset ℕ) (H1 H2 : FinGraph) (π : List ℕ) (a b : ℕ) : Prop :=
  b ≤ H1.verts.card ∧
  ∀ j < b,
    H1.toSimpleGraph.Adj (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD a 0)
      (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD j 0) ↔
    H2.toSimpleGraph.Adj
      (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
        (if a < X.card then a else X.card + π.getD (a - X.card) 0) 0)
      (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
        (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)

set_option maxHeartbeats 1200000 in
theorem clCheckIsoRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clCheckIsoRow) :
    Meets ws prog f ((clCheckIsoRowSpec ws).withCost fun (_, _, _, H1, _, _, _) _ =>
      80 * H1.verts.card + 80) := by
  sep_enter ⟨c, ell, X, H1, H2, π, a⟩ with hX hv1 hv2 hcard_eq ha hpi_val hws
  sep_words
  let M := clMaxVerts c ell
  let xList := X.sort (· ≤ ·)
  let y1 := (H1.verts \ X).sort (· ≤ ·)
  let y2 := (H2.verts \ X).sort (· ≤ ·)
  let pos1 := (xList ++ y1).map fun u => (H1.verts.sort (· ≤ ·)).idxOf u
  let pos2 := (xList ++ y2).map fun u => (H2.verts.sort (· ≤ ·)).idxOf u
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hk1_le : H1.verts.card ≤ M := clEntryValid_card_le hX hv1
  have hk2_le : H2.verts.card ≤ M := clEntryValid_card_le hX hv2
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM_lt : M < 2 ^ ws := by wr_omega
  have hy1_len : y1.length = (H1.verts \ X).card := Finset.length_sort _
  have hpi_len : π.length = y1.length := by have := hpi_val.1; rw [List.length_replicate] at this; exact this
  have hpi_lt : ∀ t (ht : t < y1.length), π.getD t 0 < y1.length := fun t ht => by
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]
    have := hpi_val.2 t (by wr_omega); rw [List.getElem_replicate] at this; exact this
  have hb1 : X ⊆ H1.verts := hv1.2.1
  have hb2 : X ⊆ H2.verts := hv2.2.1
  have hX_add_y1 : X.card + y1.length = H1.verts.card := by
    rw [hy1_len]; have := Finset.card_sdiff_add_card_eq_card hb1; wr_omega
  have hmap_lt : ∀ t < H1.verts.card, (if t < X.card then t else X.card + π.getD (t - X.card) 0) < H2.verts.card := by
    intro t ht; split_ifs with hlt
    · wr_omega
    · have := hpi_lt (t - X.card) (by wr_omega); wr_omega
  have hpos1_len : pos1.length = H1.verts.card := (pos_idx_lt_and_getElem hb1 ha).1
  have hpos2_len : pos2.length = H2.verts.card := (pos_idx_lt_and_getElem (a := a) hb2 (by wr_omega)).1
  have hadj1_end : padj1 + M * M ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [encodeClAdj_length]; exact Nat.mul_pos hM_pos hM_pos))
    rwa [encodeClAdj_length] at this
  have hadj2_end : padj2 + M * M ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [encodeClAdj_length]; exact Nat.mul_pos hM_pos hM_pos))
    rwa [encodeClAdj_length] at this
  have hppos1_end : ppos1 + H1.verts.card ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hpos1_len]; wr_omega)); rwa [hpos1_len] at this
  have hppos2_end : ppos2 + H2.verts.card ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hpos2_len]; wr_omega)); rwa [hpos2_len] at this
  have hppi_end : 0 < π.length → ppi + π.length ≤ 2 ^ ws := fun hp =>
    hwords_5 (List.ne_nil_of_length_pos hp)
  have hu1_spec := pos_idx_lt_and_getElem hb1 ha
  wr_set ma0 := if a < X.card then a else X.card + π.getD (a - X.card) 0
  have hma0_lt : ma0 < H2.verts.card := hmap_lt a ha
  have hu2_spec := pos_idx_lt_and_getElem hb2 hma0_lt
  have ha_pos1 : a < pos1.length := by wr_omega
  have hma0_pos2 : ma0 < pos2.length := by wr_omega
  have hu1_get : pos1[a]'ha_pos1 = pos1.getD a 0 := (List.getD_eq_getElem _ 0 ha_pos1).symm
  have hu2_get : pos2[ma0]'hma0_pos2 = pos2.getD ma0 0 := (List.getD_eq_getElem _ 0 hma0_pos2).symm
  have hu1_lt_M : pos1.getD a 0 < M := lt_of_lt_of_le hu1_spec.2.1 hk1_le
  have hu2_lt_M : pos2.getD ma0 0 < M := lt_of_lt_of_le hu2_spec.2.1 hk2_le
  have hu1_M : pos1.getD a 0 * M < M * M := Nat.mul_lt_mul_of_pos_right hu1_lt_M hM_pos
  have hu2_M : pos2.getD ma0 0 * M < M * M := Nat.mul_lt_mul_of_pos_right hu2_lt_M hM_pos
  have hu1_M_ws : pos1.getD a 0 * clMaxVerts c ell < 2 ^ ws := by dsimp only [M] at hu1_M; wr_omega
  have hu2_M_ws : pos2.getD ma0 0 * clMaxVerts c ell < 2 ^ ws := by dsimp only [M] at hu2_M; wr_omega
  have hrow1_lt : padj1 + pos1.getD a 0 * M < 2 ^ ws := by wr_omega
  have hrow2_lt : padj2 + pos2.getD ma0 0 * M < 2 ^ ws := by wr_omega
  sep_step -- u1 := mem[ppos1 + a]
  sep_step -- u2 := mem[ppos2 + ma]
  rw [hu1_get] at hu1
  rw [hu2_get] at hu2
  subst u1; subst u2
  sep_step -- row1 := padj1 + u1 * M
  sep_step -- row2 := padj2 + u2 * M
  sep_step -- b := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[padj1, padj2, M, ppos1, ppos2, X.card, ppi, H1.verts.card, a, ma0,
        pos1.getD a 0, pos2.getD ma0 0,
        padj1 + pos1.getD a 0 * M, padj2 + pos2.getD ma0 0 * M,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      ClCheckIsoRowInv X H1 H2 π a st.1,
      80 * (H1.verts.card - st.1) + 12,
      [Assn.list padj1 (encodeClAdj M H1), Assn.list padj2 (encodeClAdj M H2),
       Assn.list ppos1 pos1, Assn.list ppos2 pos2, Assn.list ppi π]⟩ : SInv))
    (fun st => H1.verts.card - st.1)
    from (0, 0, 0, 0, 0, 0, 0)
    with ⟨b, v1_0, mb_0, pb_0, v2_0, e1_0, e2_0⟩
  · rw [ClCheckIsoRowInv_def] at hinv
    rcases hinv with ⟨hb_le, hpre⟩
    have hb_lt : b < H1.verts.card := by wr_omega
    have hb1_lt : b + 1 < 2 ^ ws := by wr_omega
    have hv1_spec := pos_idx_lt_and_getElem hb1 hb_lt
    wr_set mb_v := if b < X.card then b else X.card + π.getD (b - X.card) 0
    have hmb_lt : mb_v < H2.verts.card := hmap_lt b hb_lt
    have hv2_spec := pos_idx_lt_and_getElem hb2 hmb_lt
    have hb_pos1 : b < pos1.length := by wr_omega
    have hmb_pos2 : mb_v < pos2.length := by wr_omega
    have hv1_get : pos1[b]'hb_pos1 = pos1.getD b 0 := (List.getD_eq_getElem _ 0 hb_pos1).symm
    have hv2_get : pos2[mb_v]'hmb_pos2 = pos2.getD mb_v 0 := (List.getD_eq_getElem _ 0 hmb_pos2).symm
    have hv1_lt_M : pos1.getD b 0 < M := lt_of_lt_of_le hv1_spec.2.1 hk1_le
    have hv2_lt_M : pos2.getD mb_v 0 < M := lt_of_lt_of_le hv2_spec.2.1 hk2_le
    have hidx1_lt : pos1.getD a 0 * M + pos1.getD b 0 < M * M := by wr_nlinarith
    have hidx2_lt : pos2.getD ma0 0 * M + pos2.getD mb_v 0 < M * M := by wr_nlinarith
    have hidx1_len : pos1.getD a 0 * M + pos1.getD b 0 < (encodeClAdj M H1).length := by
      rw [encodeClAdj_length]; exact hidx1_lt
    have hidx2_len : pos2.getD ma0 0 * M + pos2.getD mb_v 0 < (encodeClAdj M H2).length := by
      rw [encodeClAdj_length]; exact hidx2_lt
    have he1_val : (encodeClAdj M H1)[pos1.getD a 0 * M + pos1.getD b 0]'hidx1_len =
        if H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 hidx1_len, encodeClAdj_getD_lt hk1_le hu1_spec.2.1 hv1_spec.2.1,
        hu1_spec.2.2, hv1_spec.2.2]
    have he2_val : (encodeClAdj M H2)[pos2.getD ma0 0 * M + pos2.getD mb_v 0]'hidx2_len =
        if H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0) ((xList ++ y2).getD mb_v 0) then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 hidx2_len, encodeClAdj_getD_lt hk2_le hu2_spec.2.1 hv2_spec.2.1,
        hu2_spec.2.2, hv2_spec.2.2]
    sep_step -- v1 := mem[ppos1 + b]
    sep_step -- if b < lx
    · have hmb_eq : b = mb_v := by simp [mb_v, hcond_1]
      have hv2_get' : pos2[b]'(by wr_omega) = pos2.getD mb_v 0 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), hmb_eq]
      sep_step -- mb := b
      sep_step -- v2 := mem[ppos2 + mb]
      have hr1_lt : padj1 + pos1.getD a 0 * M + pos1[b]'hb_pos1 < 2 ^ ws := by rw [hv1_get]; wr_omega
      have hr2_lt : padj2 + pos2.getD ma0 0 * M + pos2[b]'(by wr_omega) < 2 ^ ws := by rw [hv2_get']; wr_omega
      sep_step -- e1 := mem[row1 + v1]
      sep_step -- e2 := mem[row2 + v2]
      subst e1; subst e2
      sep_step -- if e1 == e2
      · have hiff_b : H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
            H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0) ((xList ++ y2).getD mb_v 0) := by
          have h12 : (encodeClAdj M H1)[pos1.getD a 0 * M + pos1.getD b 0]'hidx1_len =
              (encodeClAdj M H2)[pos2.getD ma0 0 * M + pos2.getD mb_v 0]'hidx2_len := by
            simpa only [hv1_get, hv2_get'] using hcond_2
          rw [he1_val, he2_val] at h12
          exact bool_nat_eq_iff h12
        have hinv' : ClCheckIsoRowInv X H1 H2 π a (b + 1) := by
          rw [ClCheckIsoRowInv_def]
          refine ⟨by wr_omega, fun j hj => ?_⟩
          by_cases hjb : j = b
          · subst hjb; exact hiff_b
          · exact hpre j (by wr_omega)
        sep_step -- b := b + 1
      · have hnot : ¬ (∀ j < H1.verts.card,
            H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD j 0) ↔
            H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0)
              ((xList ++ y2).getD (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)) := by
          intro hall
          have h12 : (encodeClAdj M H1)[pos1.getD a 0 * M + pos1.getD b 0]'hidx1_len ≠
              (encodeClAdj M H2)[pos2.getD ma0 0 * M + pos2.getD mb_v 0]'hidx2_len := by
            simpa only [hv1_get, hv2_get'] using hcond_2
          rw [he1_val, he2_val] at h12
          have hb_iff : H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
              H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0) ((xList ++ y2).getD mb_v 0) := hall b hb_lt
          exact h12 (if_congr hb_iff rfl rfl)
        have hret : (0 : ℕ) = if (∀ j < H1.verts.card,
            H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD j 0) ↔
            H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0)
              ((xList ++ y2).getD (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)) then 1 else 0 := by
          simp only [hnot, ↓reduceIte]
        sep_step -- return 0
    · have hpi_b : b - X.card < π.length := by wr_omega
      have hppi_b : ppi + (b - X.card) < 2 ^ ws := by have := hppi_end (by wr_omega); wr_omega
      have hpi_get : π[b - X.card]'hpi_b = π.getD (b - X.card) 0 := (List.getD_eq_getElem _ 0 hpi_b).symm
      have hmb_eq : X.card + π[b - X.card]'hpi_b = mb_v := by rw [hpi_get]; simp [mb_v, hcond_1]
      have hmb_ws : X.card + π[b - X.card]'hpi_b < 2 ^ ws := by rw [hmb_eq]; wr_omega
      sep_step -- seq_assoc
      sep_step -- pb_v := mem[ppi + (b - lx)]
      subst pb_v
      sep_step -- mb := lx + pb_v
      rw [hmb_eq] at hmb
      subst mb
      sep_step -- v2 := mem[ppos2 + mb]
      have hr1_lt : padj1 + pos1.getD a 0 * M + pos1[b]'hb_pos1 < 2 ^ ws := by rw [hv1_get]; wr_omega
      have hr2_lt : padj2 + pos2.getD ma0 0 * M + pos2[mb_v]'hmb_pos2 < 2 ^ ws := by rw [hv2_get]; wr_omega
      sep_step -- e1 := mem[row1 + v1]
      sep_step -- e2 := mem[row2 + v2]
      subst e1; subst e2
      sep_step -- if e1 == e2
      · have hiff_b : H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
            H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0) ((xList ++ y2).getD mb_v 0) := by
          have h12 : (encodeClAdj M H1)[pos1.getD a 0 * M + pos1.getD b 0]'hidx1_len =
              (encodeClAdj M H2)[pos2.getD ma0 0 * M + pos2.getD mb_v 0]'hidx2_len := by
            simpa only [hv1_get, hv2_get] using hcond_2
          rw [he1_val, he2_val] at h12
          exact bool_nat_eq_iff h12
        have hinv' : ClCheckIsoRowInv X H1 H2 π a (b + 1) := by
          rw [ClCheckIsoRowInv_def]
          refine ⟨by wr_omega, fun j hj => ?_⟩
          by_cases hjb : j = b
          · subst hjb; exact hiff_b
          · exact hpre j (by wr_omega)
        sep_step -- b := b + 1
      · have hnot : ¬ (∀ j < H1.verts.card,
            H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD j 0) ↔
            H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0)
              ((xList ++ y2).getD (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)) := by
          intro hall
          have h12 : (encodeClAdj M H1)[pos1.getD a 0 * M + pos1.getD b 0]'hidx1_len ≠
              (encodeClAdj M H2)[pos2.getD ma0 0 * M + pos2.getD mb_v 0]'hidx2_len := by
            simpa only [hv1_get, hv2_get] using hcond_2
          rw [he1_val, he2_val] at h12
          have hb_iff : H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
              H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0) ((xList ++ y2).getD mb_v 0) := hall b hb_lt
          exact h12 (if_congr hb_iff rfl rfl)
        have hret : (0 : ℕ) = if (∀ j < H1.verts.card,
            H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD j 0) ↔
            H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0)
              ((xList ++ y2).getD (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)) then 1 else 0 := by
          simp only [hnot, ↓reduceIte]
        sep_step -- return 0
  · rw [ClCheckIsoRowInv_def] at hinv
    rcases hinv with ⟨hb_le, hpre⟩
    have hb_eq : b = H1.verts.card := by wr_omega
    subst hb_eq
    have hpre' : ∀ j < H1.verts.card,
        H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD j 0) ↔
        H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0)
          ((xList ++ y2).getD (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0) := hpre
    have hret : (1 : ℕ) = if (∀ j < H1.verts.card,
        H1.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD j 0) ↔
        H2.toSimpleGraph.Adj ((xList ++ y2).getD ma0 0)
          ((xList ++ y2).getD (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)) then 1 else 0 := by
      simp only [eq_true hpre', ↓reduceIte]
    sep_step -- return 1

/-- Checks whether `π` satisfies `IsIsoPerm X H1 H2 π` (given `OdoValid π (replicate r r)`). -/
wram_def clCheckIsoPerm (nodupP rowP : ℕ) (padj1, padj2, M, ppos1, ppos2, lx, r, ppi) {
  nd := nodupP(ppi, r)
  if nd == 0 {
    return 0
  }
  k := lx + r
  a := 0
  while a < k {
    if a < lx {
      ok := rowP(padj1, padj2, M, ppos1, ppos2, lx, ppi, k, a, a)
    } else {
      pa_v := mem[ppi + (a - lx)]
      ma := lx + pa_v
      ok := rowP(padj1, padj2, M, ppos1, ppos2, lx, ppi, k, a, ma)
    }
    if ok == 0 {
      return 0
    }
    a := a + 1
  }
  return 1
}

noncomputable def clCheckIsoPermSpec (ws : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × FinGraph × FinGraph × List ℕ) where
  pre := fun (c, ell, X, H1, H2, π) args =>
    ⨆ (padj1 : ℕ) (padj2 : ℕ) (ppos1 : ℕ) (ppos2 : ℕ) (ppi : ℕ),
      let M := clMaxVerts c ell
      let xList := X.sort (· ≤ ·)
      let y1 := (H1.verts \ X).sort (· ≤ ·)
      let y2 := (H2.verts \ X).sort (· ≤ ·)
      let pos1 := (xList ++ y1).map fun u => (H1.verts.sort (· ≤ ·)).idxOf u
      let pos2 := (xList ++ y2).map fun u => (H2.verts.sort (· ≤ ·)).idxOf u
      ⌜args = [padj1, padj2, M, ppos1, ppos2, X.card, y1.length, ppi] ∧
        X.card ≤ ell + 1 ∧ ClEntryValid c ell X (0, H1) ∧ ClEntryValid c ell X (0, H2) ∧
        H1.verts.card = H2.verts.card ∧
        OdoValid π (List.replicate y1.length y1.length) ∧
        M * M + 32 < 2 ^ ws⌝ *
      Assn.list padj1 (encodeClAdj M H1) *
      Assn.list padj2 (encodeClAdj M H2) *
      Assn.list ppos1 pos1 *
      Assn.list ppos2 pos2 *
      Assn.list ppi π
  post := fun (c, ell, X, H1, H2, π) args r =>
    ⨆ (padj1 : ℕ) (padj2 : ℕ) (ppos1 : ℕ) (ppos2 : ℕ) (ppi : ℕ),
      let M := clMaxVerts c ell
      let xList := X.sort (· ≤ ·)
      let y1 := (H1.verts \ X).sort (· ≤ ·)
      let y2 := (H2.verts \ X).sort (· ≤ ·)
      let pos1 := (xList ++ y1).map fun u => (H1.verts.sort (· ≤ ·)).idxOf u
      let pos2 := (xList ++ y2).map fun u => (H2.verts.sort (· ≤ ·)).idxOf u
      ⌜args = [padj1, padj2, M, ppos1, ppos2, X.card, y1.length, ppi] ∧
        r = if IsIsoPerm X H1 H2 π then 1 else 0⌝ *
      Assn.list padj1 (encodeClAdj M H1) *
      Assn.list padj2 (encodeClAdj M H2) *
      Assn.list ppos1 pos1 *
      Assn.list ppos2 pos2 *
      Assn.list ppi π

private irreducible_def ClCheckIsoPermInv (X : Finset ℕ) (H1 H2 : FinGraph) (π : List ℕ) (a : ℕ) : Prop :=
  a ≤ H1.verts.card ∧
  ∀ i < a, ∀ j < H1.verts.card,
    H1.toSimpleGraph.Adj (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD i 0)
      (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD j 0) ↔
    H2.toSimpleGraph.Adj
      (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
        (if i < X.card then i else X.card + π.getD (i - X.card) 0) 0)
      (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
        (if j < X.card then j else X.card + π.getD (j - X.card) 0) 0)

theorem clCheckIsoPerm_meets {ws : ℕ} {prog : Program} {f nodupP rowP : ℕ}
    {Tnd Trow : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clCheckIsoPerm nodupP rowP))
    (hnd : Meets ws prog nodupP ((clCheckNodupSpec ws).withCost fun xs _ => Tnd xs.length))
    (hrow : Meets ws prog rowP ((clCheckIsoRowSpec ws).withCost fun (_, _, _, H1, _, _, _) _ => Trow H1.verts.card)) :
    Meets ws prog f ((clCheckIsoPermSpec ws).withCost fun (_, _, X, H1, _, _) _ =>
      Tnd (H1.verts \ X).card + H1.verts.card * (Trow H1.verts.card + 90) + 60) := by
  sep_enter ⟨c, ell, X, H1, H2, π⟩ with hX hv1 hv2 hcard_eq hpi_val hws
  sep_words
  let M := clMaxVerts c ell
  have hM2_ws : M * M + 32 < 2 ^ ws := hws
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hk1_le : H1.verts.card ≤ M := clEntryValid_card_le hX hv1
  have hy1_len : ((H1.verts \ X).sort (· ≤ ·)).length = (H1.verts \ X).card := Finset.length_sort _
  have hpi_len : π.length = ((H1.verts \ X).sort (· ≤ ·)).length := by
    have := hpi_val.1; rw [List.length_replicate] at this; exact this
  have hk_eq : X.card + ((H1.verts \ X).sort (· ≤ ·)).length = H1.verts.card := by
    rw [hy1_len]; have h := Finset.card_sdiff_add_card_eq_card hv1.2.1; dsimp only at h; wr_omega
  have hlen_x : (X.sort (· ≤ ·)).length = X.card := Finset.length_sort _
  have hpi_lt_ws : π.length + 2 < 2 ^ ws := by wr_omega
  have hppi_end : 0 < π.length → ppi + π.length ≤ 2 ^ ws := fun hp =>
    hwords_5 (List.ne_nil_of_length_pos hp)
  have hpi_lt : ∀ t (ht : t < π.length), π[t]'ht < π.length := fun t ht => by
    have := hpi_val.2 t (by wr_omega); rw [List.getElem_replicate] at this; wr_omega
  sep_step from π -- nd := nodupP(ppi, r)
  subst nd
  sep_step -- if nd == 0
  · have hnot_nd : ¬ π.Nodup := by by_contra h; simp [h] at hcond
    have hret : (0 : ℕ) = if IsIsoPerm X H1 H2 π then 1 else 0 := by
      have hno : ¬ IsIsoPerm X H1 H2 π := fun h => hnot_nd h.2.1
      simp only [hno, ↓reduceIte]
    sep_step -- return 0
    rw [hpi_len, hy1_len]; push_cast
    have : (0 : ℤ) ≤ (H1.verts.card : ℤ) * ((Trow H1.verts.card : ℤ) + 90) :=
      mul_nonneg (Nat.cast_nonneg _) (by wr_linarith [Nat.cast_nonneg (α := ℤ) (Trow H1.verts.card)])
    wr_linarith
  · sep_step -- skip
    have hpi_nd : π.Nodup := by by_contra h; simp [h] at hcond
    sep_step -- k := lx + r
    rw [hk_eq] at hk; subst k
    sep_step -- a := 0
    generalize hsc_def : Trow H1.verts.card + 90 = stepC
    sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
      (⟨[padj1, padj2, M, ppos1, ppos2, X.card, ((H1.verts \ X).sort (· ≤ ·)).length, ppi,
          if π.Nodup then 1 else 0, H1.verts.card, st.1, st.2.1, st.2.2.1, st.2.2.2],
        ClCheckIsoPermInv X H1 H2 π st.1,
        (H1.verts.card - st.1) * stepC + 12,
        [Assn.list padj1 (encodeClAdj M H1), Assn.list padj2 (encodeClAdj M H2),
         Assn.list ppos1 (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).map fun u => (H1.verts.sort (· ≤ ·)).idxOf u),
         Assn.list ppos2 (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).map fun u => (H2.verts.sort (· ≤ ·)).idxOf u),
         Assn.list ppi π]⟩ : SInv))
      (fun st => H1.verts.card - st.1)
      from (0, 0, 0, 0)
      with ⟨a, ok0, pav0, ma0⟩
    · rw [ClCheckIsoPermInv_def] at hinv
      rcases hinv with ⟨ha_le, hpre⟩
      have ha_lt : a < H1.verts.card := by wr_omega
      have ha1_lt : a + 1 < 2 ^ ws := by wr_omega
      have hsc_eq : (stepC : ℤ) = Trow H1.verts.card + 90 := by rw [← hsc_def]; push_cast; ring
      have hmul_a : ((H1.verts.card : ℤ) - (a : ℤ)) * (stepC : ℤ) =
          (stepC : ℤ) + ((H1.verts.card : ℤ) - ((a : ℤ) + 1)) * (stepC : ℤ) := by ring
      have hrem_nn : (0 : ℤ) ≤ ((H1.verts.card : ℤ) - ((a : ℤ) + 1)) * (stepC : ℤ) := by
        have : (0 : ℤ) ≤ (H1.verts.card : ℤ) - ((a : ℤ) + 1) := by wr_omega
        positivity
      sep_step -- if a < lx
      · have hma_eq : a = if a < X.card then a else X.card + π.getD (a - X.card) 0 := by
          simp only [hcond_2, ↓reduceIte]
        sep_step from (c, ell, X, H1, H2, π, a) -- ok := rowP(...)
        subst ok
        sep_step -- if ok == 0
        · have hnot_row : ¬ (∀ b < H1.verts.card,
              H1.toSimpleGraph.Adj (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD a 0)
                (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD b 0) ↔
              H2.toSimpleGraph.Adj
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if a < X.card then a else X.card + π.getD (a - X.card) 0) 0)
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if b < X.card then b else X.card + π.getD (b - X.card) 0) 0)) := by
            intro hall; simp only [eq_true hall, ↓reduceIte] at hcond_3; wr_omega
          have hnot_iso : ¬ IsIsoPerm X H1 H2 π := by
            intro hiso; apply hnot_row; intro b hb
            have := hiso.2.2 a b (by wr_omega) (by wr_omega)
            simpa [hlen_x] using this
          have hret : (0 : ℕ) = if IsIsoPerm X H1 H2 π then 1 else 0 := by simp only [hnot_iso, ↓reduceIte]
          sep_step -- return 0
        · sep_step -- skip
          have hrow_ok : ∀ b < H1.verts.card,
              H1.toSimpleGraph.Adj (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD a 0)
                (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD b 0) ↔
              H2.toSimpleGraph.Adj
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if a < X.card then a else X.card + π.getD (a - X.card) 0) 0)
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if b < X.card then b else X.card + π.getD (b - X.card) 0) 0) := by
            by_contra hall; simp only [hall, ↓reduceIte] at hcond_3; exact hcond_3 rfl
          have hinv' : ClCheckIsoPermInv X H1 H2 π (a + 1) := by
            rw [ClCheckIsoPermInv_def]
            refine ⟨by wr_omega, fun i hi j hj => ?_⟩
            by_cases hia : i = a
            · subst hia; exact hrow_ok j hj
            · exact hpre i (by wr_omega) j hj
          sep_step -- a := a + 1
      · have hpi_a : a - X.card < π.length := by wr_omega
        have hppi_a : ppi + (a - X.card) < 2 ^ ws := by have := hppi_end (by wr_omega); wr_omega
        have hma_lt_ws : X.card + π[a - X.card]'hpi_a < 2 ^ ws := by have := hpi_lt _ hpi_a; wr_omega
        have hnot_lt_x : ¬ a < X.card := by wr_omega
        have hma_eq : X.card + π[a - X.card]'hpi_a =
            if a < X.card then a else X.card + π.getD (a - X.card) 0 := by
          simp only [hnot_lt_x, ↓reduceIte, List.getD_eq_getElem _ 0 hpi_a]
        sep_step -- seq_assoc
        sep_step -- pa_v := mem[ppi + (a - lx)]
        subst pa_v
        sep_step -- seq_assoc
        sep_step -- ma := lx + pa_v
        subst ma
        sep_step from (c, ell, X, H1, H2, π, a) -- ok := rowP(...)
        subst ok
        sep_step -- if ok == 0
        · have hnot_row : ¬ (∀ b < H1.verts.card,
              H1.toSimpleGraph.Adj (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD a 0)
                (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD b 0) ↔
              H2.toSimpleGraph.Adj
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if a < X.card then a else X.card + π.getD (a - X.card) 0) 0)
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if b < X.card then b else X.card + π.getD (b - X.card) 0) 0)) := by
            intro hall; simp only [eq_true hall, ↓reduceIte] at hcond_3; wr_omega
          have hnot_iso : ¬ IsIsoPerm X H1 H2 π := by
            intro hiso; apply hnot_row; intro b hb
            have := hiso.2.2 a b (by wr_omega) (by wr_omega)
            simpa [hlen_x] using this
          have hret : (0 : ℕ) = if IsIsoPerm X H1 H2 π then 1 else 0 := by simp only [hnot_iso, ↓reduceIte]
          sep_step -- return 0
        · sep_step -- skip
          have hrow_ok : ∀ b < H1.verts.card,
              H1.toSimpleGraph.Adj (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD a 0)
                (((X.sort (· ≤ ·)) ++ (H1.verts \ X).sort (· ≤ ·)).getD b 0) ↔
              H2.toSimpleGraph.Adj
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if a < X.card then a else X.card + π.getD (a - X.card) 0) 0)
                (((X.sort (· ≤ ·)) ++ (H2.verts \ X).sort (· ≤ ·)).getD
                  (if b < X.card then b else X.card + π.getD (b - X.card) 0) 0) := by
            by_contra hall; simp only [hall, ↓reduceIte] at hcond_3; exact hcond_3 rfl
          have hinv' : ClCheckIsoPermInv X H1 H2 π (a + 1) := by
            rw [ClCheckIsoPermInv_def]
            refine ⟨by wr_omega, fun i hi j hj => ?_⟩
            by_cases hia : i = a
            · subst hia; exact hrow_ok j hj
            · exact hpre i (by wr_omega) j hj
          sep_step -- a := a + 1
    · rw [ClCheckIsoPermInv_def] at hinv
      rcases hinv with ⟨ha_le, hpre⟩
      have ha_eq : a = H1.verts.card := by wr_omega
      subst ha_eq
      have hiso : IsIsoPerm X H1 H2 π := by
        refine ⟨hpi_val, hpi_nd, fun i j hi hj => ?_⟩
        simpa [hlen_x] using hpre i (by wr_omega) j (by wr_omega)
      have hret : (1 : ℕ) = if IsIsoPerm X H1 H2 π then 1 else 0 := by simp only [hiso, ↓reduceIte]
      sep_step -- return 1
    · rw [← hsc_def, hpi_len, hy1_len]; push_cast; wr_linarith

/-- Scratch words needed by `clFixBndIso`: `6 * M` words holding
`y1[M]`, `y2[M]`, `pos1[M]`, `pos2[M]`, `bounds[M]`, `pi[M]`. -/
def clFixBndIsoScrWords (M : ℕ) : ℕ := 6 * M

/-- Decides `FixBndIso X q₁.2 q₂.2` on two flat closure-automaton entries by enumerating all
functions `π : Fin r → Fin r` (`r = |H₁.verts \ X| ≤ c`) via `odoNext` and testing `clCheckIsoPerm`
(`O((c+1)^c * M^2 + M * (M + lx + 1) + 1)`). -/
wram_def clFixBndIso (fillP diffP buildPosP checkPermP odoP : ℕ)
    (p1, p2, M, px, lx, pscr) {
  k1 := mem[p1 + 1]
  k2 := mem[p2 + 1]
  if k1 == k2 {
    _r := 0
  } else {
    return 0
  }
  pv1 := p1 + 2
  pv2 := p2 + 2
  padj1 := pv1 + M
  padj2 := pv2 + M
  py1 := pscr
  py2 := py1 + M
  ppos1 := py2 + M
  ppos2 := ppos1 + M
  pbounds := ppos2 + M
  ppi := pbounds + M
  r := diffP(pv1, k1, px, lx, py1)
  _r := diffP(pv2, k2, px, lx, py2)
  _r := buildPosP(pv1, k1, px, lx, py1, r, ppos1)
  _r := buildPosP(pv2, k2, px, lx, py2, r, ppos2)
  _r := fillP(pbounds, r, r)
  _r := fillP(ppi, r, 0)
  more := 1
  found := 0
  while more {
    ok := checkPermP(padj1, padj2, M, ppos1, ppos2, lx, r, ppi)
    if ok == 1 {
      found := 1
      more := 0
    } else {
      more := odoP(ppi, pbounds, r)
    }
  }
  return found
}

noncomputable def clFixBndIsoSpec (ws : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × (ℕ × FinGraph) × (ℕ × FinGraph)) where
  pre := fun (c, ell, X, q1, q2) args =>
    ⨆ (p1 : ℕ) (p2 : ℕ) (px : ℕ) (pscr : ℕ),
      let M := clMaxVerts c ell
      ⌜args = [p1, p2, M, px, X.card, pscr] ∧
        X.card ≤ ell + 1 ∧ ClEntryValid c ell X q1 ∧ ClEntryValid c ell X q2 ∧
        6 * M + M * M + X.card + 32 < 2 ^ ws⌝ *
      Assn.list p1 (encodeClEntry c ell q1) *
      Assn.list p2 (encodeClEntry c ell q2) *
      Assn.list px (X.sort (· ≤ ·)) *
      Assn.block pscr (clFixBndIsoScrWords M)
  post := fun (c, ell, X, q1, q2) args r =>
    ⨆ (p1 : ℕ) (p2 : ℕ) (px : ℕ) (pscr : ℕ),
      let M := clMaxVerts c ell
      ⌜args = [p1, p2, M, px, X.card, pscr] ∧
        r = if FixBndIso X q1.2 q2.2 then 1 else 0⌝ *
      Assn.list p1 (encodeClEntry c ell q1) *
      Assn.list p2 (encodeClEntry c ell q2) *
      Assn.list px (X.sort (· ≤ ·)) *
      Assn.block pscr (clFixBndIsoScrWords M)

/-- Cost upper bound of `clFixBndIso` (`(c + 1)^c * (M^2 + 1) + M * (M + lx + 1) + 1`). -/
def clFixBndIsoCost (c ell lx : ℕ) : ℕ :=
  let M := clMaxVerts c ell
  (c + 1) ^ c * (M * M + 1) + M * (M + lx + 1) + 1

private irreducible_def ClFixBndIsoInv (X : Finset ℕ) (H1 H2 : FinGraph) (bs : List ℕ)
    (more found : ℕ) (cur : List ℕ) : Prop :=
  more ≤ 1 ∧ found ≤ 1 ∧ OdoValid cur bs ∧
  (found = 1 → more = 0 ∧ ∃ π, IsIsoPerm X H1 H2 π) ∧
  (found = 0 → more = 1 → ∀ π, OdoValid π bs → odoVal π bs < odoVal cur bs → ¬ IsIsoPerm X H1 H2 π) ∧
  (found = 0 → more = 0 → ∀ π, OdoValid π bs → ¬ IsIsoPerm X H1 H2 π)

set_option maxHeartbeats 1600000 in
theorem clFixBndIso_meets {ws : ℕ} {prog : Program}
    {f fillP diffP buildPosP checkPermP odoP : ℕ}
    {Tfill Todo Tcp : ℕ → ℕ} {Tdiff Tbp : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clFixBndIso fillP diffP buildPosP checkPermP odoP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hdiff : Meets ws prog diffP ((clSortedDiffSpec ws).withCost fun (as, bs, _) _ => Tdiff as.length bs.length))
    (hbp : Meets ws prog buildPosP ((clBuildPosSpec ws).withCost fun (vs, xs, ys) _ => Tbp vs.length (xs.length + ys.length)))
    (hcp : Meets ws prog checkPermP ((clCheckIsoPermSpec ws).withCost fun (_, _, _, H1, _, _) _ => Tcp H1.verts.card))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b)
    (hdiff_mono : ∀ a1 a2 b, a1 ≤ a2 → Tdiff a1 b ≤ Tdiff a2 b)
    (hbp_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tbp a1 b1 ≤ Tbp a2 b2)
    (hcp_mono : ∀ a b, a ≤ b → Tcp a ≤ Tcp b)
    (hodo_mono : ∀ a b, a ≤ b → Todo a ≤ Todo b) :
    Meets ws prog f ((clFixBndIsoSpec ws).withCost fun (c, ell, X, _, _) _ =>
      let M := clMaxVerts c ell
      2 * Tdiff M X.card + 2 * Tbp M M + 2 * Tfill M +
        (c + 1) ^ c * (Tcp M + Todo M + 80) + 180) := by
  sep_enter ⟨c, ell, X, q1, q2⟩ with hX hv1 hv2 hws
  sep_apply (show Assn.block pscr (clFixBndIsoScrWords (clMaxVerts c ell)) =
    ⨆ initS : List ℕ, ⌜initS.length = clFixBndIsoScrWords (clMaxVerts c ell)⌝ * Assn.list pscr initS from rfl)
  sep_words
  let M := clMaxVerts c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hcard1 : q1.2.verts.card ≤ M := clEntryValid_card_le hX hv1
  have hcard2 : q2.2.verts.card ≤ M := clEntryValid_card_le hX hv2
  have hlen1 : (encodeClEntry c ell q1).length = clEntryWords c ell := encodeClEntry_length hcard1
  have hlen2 : (encodeClEntry c ell q2).length = clEntryWords c ell := encodeClEntry_length hcard2
  have hp1_end : p1 + clEntryWords c ell ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen1]; exact clEntryWords_pos c ell)); wr_omega
  have hp2_end : p2 + clEntryWords c ell ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hlen2]; exact clEntryWords_pos c ell)); wr_omega
  have hscr_end : pscr + 6 * M ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by unfold clFixBndIsoScrWords at h; wr_omega))
    unfold clFixBndIsoScrWords at h; wr_omega
  have hlen1_gt : 1 < (encodeClEntry c ell q1).length := by
    rw [hlen1]; unfold clEntryWords; dsimp only; wr_omega
  have hlen2_gt : 1 < (encodeClEntry c ell q2).length := by
    rw [hlen2]; unfold clEntryWords; dsimp only; wr_omega
  sep_apply (Assn.list_le_block (a := pscr) h)
  have hp1_1 : p1 + 1 < 2 ^ ws := by unfold clEntryWords at hp1_end; dsimp only at hp1_end; wr_omega
  have hp2_1 : p2 + 1 < 2 ^ ws := by unfold clEntryWords at hp2_end; dsimp only at hp2_end; wr_omega
  sep_step -- k1 := mem[p1 + 1]
  sep_step -- k2 := mem[p2 + 1]
  have hk1' : k1 = q1.2.verts.card := by rw [hk1]; unfold encodeClEntry; simp
  have hk2' : k2 = q2.2.verts.card := by rw [hk2]; unfold encodeClEntry; simp
  subst hk1'; subst hk2'
  sep_step -- if k1 == k2
  · sep_step -- _r := 0
    have hcard_eq : q1.2.verts.card = q2.2.verts.card := hcond
    have hM2_pos : 0 < clMaxVerts c ell * clMaxVerts c ell := Nat.mul_pos hM_pos hM_pos
    have hp1_2 : p1 + 2 < 2 ^ ws := by unfold clEntryWords at hp1_end; dsimp only at hp1_end; wr_omega
    have hp2_2 : p2 + 2 < 2 ^ ws := by unfold clEntryWords at hp2_end; dsimp only at hp2_end; wr_omega
    have hpadj1_lt : p1 + 2 + M < 2 ^ ws := by unfold clEntryWords at hp1_end; dsimp only [M] at hp1_end ⊢; wr_omega
    have hpadj2_lt : p2 + 2 + M < 2 ^ ws := by unfold clEntryWords at hp2_end; dsimp only [M] at hp2_end ⊢; wr_omega
    have hpscr1 : pscr + M < 2 ^ ws := by wr_omega
    have hpscr2 : pscr + M + M < 2 ^ ws := by wr_omega
    have hpscr3 : pscr + M + M + M < 2 ^ ws := by wr_omega
    have hpscr4 : pscr + M + M + M + M < 2 ^ ws := by wr_omega
    have hpscr5 : pscr + M + M + M + M + M < 2 ^ ws := by wr_omega
    sep_step -- pv1 := p1 + 2
    sep_step -- pv2 := p2 + 2
    sep_step -- padj1 := pv1 + M
    sep_step -- padj2 := pv2 + M
    sep_step -- py1 := pscr
    sep_step -- py2 := py1 + M
    sep_step -- ppos1 := py2 + M
    sep_step -- ppos2 := ppos1 + M
    sep_step -- pbounds := ppos2 + M
    sep_step -- ppi := pbounds + M
    have hsplit_scr : Assn.block pscr (clFixBndIsoScrWords M) =
        Assn.block pscr M * Assn.block (pscr + M) M *
        Assn.block (pscr + M + M) M * Assn.block (pscr + M + M + M) M *
        Assn.block (pscr + M + M + M + M) M * Assn.block (pscr + M + M + M + M + M) M := by
      unfold clFixBndIsoScrWords
      have htot : 6 * M = M + (M + (M + (M + (M + M)))) := by wr_omega
      conv_lhs => rw [htot, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
      simp only [Nat.add_assoc]; ac_rfl
    sep_apply hsplit_scr
    sep_apply (assn_encodeClEntry_split p1 hcard1)
    sep_apply (assn_encodeClEntry_split p2 hcard2)
    have hlen_x : (X.sort (· ≤ ·)).length = X.card := Finset.length_sort _
    have hlen_v1 : (q1.2.verts.sort (· ≤ ·)).length = q1.2.verts.card := Finset.length_sort _
    have hlen_v2 : (q2.2.verts.sort (· ≤ ·)).length = q2.2.verts.card := Finset.length_sort _
    sep_step from (q1.2.verts.sort (· ≤ ·), X.sort (· ≤ ·), M) -- r := diffP(pv1, k1, px, lx, py1)
    sep_step from (q2.2.verts.sort (· ≤ ·), X.sort (· ≤ ·), M) -- _r := diffP(pv2, k2, px, lx, py2)
    wr_set y1 := (q1.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))
    wr_set y2 := (q2.2.verts.sort (· ≤ ·)).filter (fun x => decide (x ∉ X.sort (· ≤ ·)))
    have hy1_eq : y1 = (q1.2.verts \ X).sort (· ≤ ·) := by
      simp only [y1]; rw [finset_sdiff_sort_eq_filter]; congr 1; ext a; simp
    have hy2_eq : y2 = (q2.2.verts \ X).sort (· ≤ ·) := by
      simp only [y2]; rw [finset_sdiff_sort_eq_filter]; congr 1; ext a; simp
    have hr_le_c : y1.length ≤ c := by rw [hy1_eq, Finset.length_sort]; exact hv1.2.2
    have hr_le_M : y1.length ≤ M := by unfold M clMaxVerts; wr_omega
    have hy2_len_eq : y2.length = y1.length := by
      rw [hy1_eq, hy2_eq, Finset.length_sort, Finset.length_sort]
      have h1 := Finset.card_sdiff_add_card_eq_card hv1.2.1
      have h2 := Finset.card_sdiff_add_card_eq_card hv2.2.1
      wr_omega
    have hk_sum1 : (X.sort (· ≤ ·)).length + y1.length = q1.2.verts.card := by
      rw [hlen_x, hy1_eq, Finset.length_sort]; have := Finset.card_sdiff_add_card_eq_card hv1.2.1; wr_omega
    have hk_sum2 : (X.sort (· ≤ ·)).length + y2.length = q2.2.verts.card := by wr_omega
    sep_apply (block_prefix_split_cl (pscr + M + M) ((X.sort (· ≤ ·)).length + y1.length) M (by wr_omega))
    sep_apply (block_prefix_split_cl (pscr + M + M + M) ((X.sort (· ≤ ·)).length + y2.length) M (by wr_omega))
    sep_step from (q1.2.verts.sort (· ≤ ·), X.sort (· ≤ ·), y1) -- _r := buildPosP(...)
    sep_step from (q2.2.verts.sort (· ≤ ·), X.sort (· ≤ ·), y2) -- _r := buildPosP(...)
    sep_apply (block_prefix_split_cl (pscr + M + M + M + M) y1.length M hr_le_M)
    sep_apply (block_prefix_split_cl (pscr + M + M + M + M + M) y1.length M hr_le_M)
    sep_apply (show Assn.block (pscr + M + M + M + M) y1.length =
      ⨆ initB : List ℕ, ⌜initB.length = y1.length⌝ * Assn.list (pscr + M + M + M + M) initB from rfl)
    sep_step -- fillP(pbounds, r, r)
    sep_apply (show Assn.block (pscr + M + M + M + M + M) y1.length =
      ⨆ initPi : List ℕ, ⌜initPi.length = y1.length⌝ * Assn.list (pscr + M + M + M + M + M) initPi from rfl)
    sep_step -- fillP(ppi, r, 0)
    have hinitB_len : initB.length = y1.length := by assumption
    have hinitPi_len : initPi.length = y1.length := by assumption
    sep_apply (show Assn.list (pscr + M + M + M + M) (List.replicate initB.length y1.length) =
      Assn.list (pscr + M + M + M + M) (List.replicate y1.length y1.length) from by rw [hinitB_len])
    sep_apply (show Assn.list (pscr + M + M + M + M + M) (List.replicate initPi.length 0) =
      Assn.list (pscr + M + M + M + M + M) (List.replicate y1.length 0) from by rw [hinitPi_len])
    sep_step -- more := 1
    sep_step -- found := 0
    generalize hbs_def : List.replicate y1.length y1.length = bs
    have hbs_len : bs.length = y1.length := by rw [← hbs_def, List.length_replicate]
    have hbs_pos : ∀ x ∈ bs, 0 < x := by
      rw [← hbs_def]; intro x hx
      rw [List.mem_replicate] at hx
      rcases hx with ⟨hne, rfl⟩; wr_omega
    have hprod_pos : 0 < bs.prod := odoProd_pos hbs_pos
    have hprod_le : bs.prod ≤ (c + 1) ^ c := by
      rw [← hbs_def, List.prod_replicate]
      calc y1.length ^ y1.length ≤ (c + 1) ^ y1.length := Nat.pow_le_pow_left (by wr_omega) _
        _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (by wr_omega) hr_le_c
    generalize hsc_def : Tcp M + Todo M + 80 = stepC
    wr_set pos1 := ((X.sort (· ≤ ·)) ++ y1).map fun u => (q1.2.verts.sort (· ≤ ·)).idxOf u
    wr_set pos2 := ((X.sort (· ≤ ·)) ++ y2).map fun u => (q2.2.verts.sort (· ≤ ·)).idxOf u
    have hpos1_eq : pos1 = ((X.sort (· ≤ ·)) ++ (q1.2.verts \ X).sort (· ≤ ·)).map fun u => (q1.2.verts.sort (· ≤ ·)).idxOf u := by
      simp only [pos1, hy1_eq]
    have hpos2_eq : pos2 = ((X.sort (· ≤ ·)) ++ (q2.2.verts \ X).sort (· ≤ ·)).map fun u => (q2.2.verts.sort (· ≤ ·)).idxOf u := by
      simp only [pos2, hy2_eq]
    have hTcp_le : (Tcp q1.2.verts.card : ℤ) ≤ Tcp M := Nat.cast_le.mpr (hcp_mono _ _ hcard1)
    have hTodo_le : (Todo y1.length : ℤ) ≤ Todo M := Nat.cast_le.mpr (hodo_mono _ _ hr_le_M)
    have hTdiff1 : (Tdiff (q1.2.verts.sort (· ≤ ·)).length (X.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M X.card :=
      Nat.cast_le.mpr (by rw [hlen_v1, hlen_x]; exact hdiff_mono _ _ _ hcard1)
    have hTdiff2 : (Tdiff (q2.2.verts.sort (· ≤ ·)).length (X.sort (· ≤ ·)).length : ℤ) ≤ Tdiff M X.card :=
      Nat.cast_le.mpr (by rw [hlen_v2, hlen_x]; exact hdiff_mono _ _ _ hcard2)
    have hTbp1 : (Tbp (q1.2.verts.sort (· ≤ ·)).length ((X.sort (· ≤ ·)).length + y1.length) : ℤ) ≤ Tbp M M :=
      Nat.cast_le.mpr (by rw [hlen_v1, hk_sum1]; exact hbp_mono _ _ _ _ hcard1 hcard1)
    have hTbp2 : (Tbp (q2.2.verts.sort (· ≤ ·)).length ((X.sort (· ≤ ·)).length + y2.length) : ℤ) ≤ Tbp M M :=
      Nat.cast_le.mpr (by rw [hlen_v2, hk_sum2]; exact hbp_mono _ _ _ _ hcard2 hcard2)
    have hTfill1 : (Tfill initB.length : ℤ) ≤ Tfill M := Nat.cast_le.mpr (by rw [hinitB_len]; exact hfill_mono _ _ hr_le_M)
    have hTfill2 : (Tfill initPi.length : ℤ) ≤ Tfill M := Nat.cast_le.mpr (by rw [hinitPi_len]; exact hfill_mono _ _ hr_le_M)
    sep_while (fun st : ℕ × ℕ × List ℕ × ℕ =>
      (⟨[p1, p2, M, px, X.card, pscr, q1.2.verts.card, q2.2.verts.card, 0,
          p1 + 2, p2 + 2, p1 + 2 + M, p2 + 2 + M,
          pscr, pscr + M, pscr + M + M, pscr + M + M + M,
          pscr + M + M + M + M, pscr + M + M + M + M + M,
          y1.length, st.1, st.2.1, st.2.2.2],
        ClFixBndIsoInv X q1.2 q2.2 bs st.1 st.2.1 st.2.2.1,
        (if st.1 = 1 then bs.prod - odoVal st.2.2.1 bs else 0) * stepC + 12,
        [Assn.list p1 [q1.1, q1.2.verts.card],
         Assn.list (p1 + 2) (q1.2.verts.sort (· ≤ ·)),
         Assn.list (p1 + 2 + q1.2.verts.card) (List.replicate (M - q1.2.verts.card) 0),
         Assn.list (p1 + 2 + M) (encodeClAdj M q1.2),
         Assn.list p2 [q2.1, q2.2.verts.card],
         Assn.list (p2 + 2) (q2.2.verts.sort (· ≤ ·)),
         Assn.list (p2 + 2 + q2.2.verts.card) (List.replicate (M - q2.2.verts.card) 0),
         Assn.list (p2 + 2 + M) (encodeClAdj M q2.2),
         Assn.list px (X.sort (· ≤ ·)),
         Assn.list pscr y1, Assn.block (pscr + y1.length) (M - y1.length),
         Assn.list (pscr + M) y2, Assn.block (pscr + M + y2.length) (M - y2.length),
         Assn.list (pscr + M + M) pos1,
         Assn.block (pscr + M + M + ((X.sort (· ≤ ·)).length + y1.length)) (M - ((X.sort (· ≤ ·)).length + y1.length)),
         Assn.list (pscr + M + M + M) pos2,
         Assn.block (pscr + M + M + M + ((X.sort (· ≤ ·)).length + y2.length)) (M - ((X.sort (· ≤ ·)).length + y2.length)),
         Assn.list (pscr + M + M + M + M) bs,
         Assn.block (pscr + M + M + M + M + y1.length) (M - y1.length),
         Assn.list (pscr + M + M + M + M + M) st.2.2.1,
         Assn.block (pscr + M + M + M + M + M + y1.length) (M - y1.length)]⟩ : SInv))
      (fun st => if st.1 = 1 then bs.prod - odoVal st.2.2.1 bs else 0)
      from (1, 0, List.replicate y1.length 0, 0)
      with ⟨more, found, cur, ok0⟩
    · rw [ClFixBndIsoInv_def] at hinv
      rcases hinv with ⟨hmore_le, hfound_le, hcur_val, hf1, hf0_1, _⟩
      have hmore1 : more = 1 := by wr_omega
      have hfound0 : found = 0 := by
        by_contra hne; have hf : found = 1 := by wr_omega
        have := (hf1 hf).1; wr_omega
      have hpre := hf0_1 hfound0 hmore1
      have hcur_len : cur.length = y1.length := by rw [hcur_val.1, hbs_len]
      have hval_lt : odoVal cur bs < bs.prod := odoVal_lt_prod hcur_val
      have hcur_val_rep : OdoValid cur (List.replicate ((q1.2.verts \ X).sort (· ≤ ·)).length ((q1.2.verts \ X).sort (· ≤ ·)).length) := by
        rwa [← hy1_eq, hbs_def]
      have hsc_eq : (stepC : ℤ) = Tcp M + Todo M + 80 := by rw [← hsc_def]; push_cast; ring
      have hstep_mul : ((bs.prod - odoVal cur bs : ℕ) : ℤ) * (stepC : ℤ) =
          (stepC : ℤ) + ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by
        have : bs.prod - odoVal cur bs = 1 + (bs.prod - odoVal cur bs - 1) := by wr_omega
        conv_lhs => rw [this]
        simp only [Nat.cast_add, Nat.cast_one]; ring
      sep_apply (show Assn.list (pscr + M + M) pos1 =
        Assn.list (pscr + M + M) (((X.sort (· ≤ ·)) ++ (q1.2.verts \ X).sort (· ≤ ·)).map fun u => (q1.2.verts.sort (· ≤ ·)).idxOf u) from
        congrArg _ hpos1_eq)
      sep_apply (show Assn.list (pscr + M + M + M) pos2 =
        Assn.list (pscr + M + M + M) (((X.sort (· ≤ ·)) ++ (q2.2.verts \ X).sort (· ≤ ·)).map fun u => (q2.2.verts.sort (· ≤ ·)).idxOf u) from
        congrArg _ hpos2_eq)
      sep_step from (c, ell, X, q1.2, q2.2, cur) -- ok := checkPermP(...)
      subst ok
      sep_apply (show Assn.list (pscr + M + M) (((X.sort (· ≤ ·)) ++ (q1.2.verts \ X).sort (· ≤ ·)).map fun u => (q1.2.verts.sort (· ≤ ·)).idxOf u) =
        Assn.list (pscr + M + M) pos1 from congrArg _ hpos1_eq.symm)
      sep_apply (show Assn.list (pscr + M + M + M) (((X.sort (· ≤ ·)) ++ (q2.2.verts \ X).sort (· ≤ ·)).map fun u => (q2.2.verts.sort (· ≤ ·)).idxOf u) =
        Assn.list (pscr + M + M + M) pos2 from congrArg _ hpos2_eq.symm)
      sep_step -- if ok == 1
      · have hiso_cur : IsIsoPerm X q1.2 q2.2 cur := by
          by_contra h; simp only [h, ↓reduceIte] at hcond_2; wr_omega
        sep_step -- found := 1
        have hinv' : ClFixBndIsoInv X q1.2 q2.2 bs 0 1 cur := by
          rw [ClFixBndIsoInv_def]
          exact ⟨by wr_omega, by wr_omega, hcur_val, fun _ => ⟨rfl, cur, hiso_cur⟩, fun h => by wr_omega, fun h => by wr_omega⟩
        sep_step -- more := 0
        · rw [hmore1]; simp only [Nat.zero_ne_one, ↓reduceIte, Nat.cast_zero, zero_mul]
          have hpos_rem : (0 : ℤ) ≤ ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by positivity
          have htodo_nn : (0 : ℤ) ≤ Todo M := Nat.cast_nonneg _
          wr_linarith
        · rw [hmore1]; simp only [Nat.zero_ne_one, ↓reduceIte]; wr_omega
      · have hnot_cur : ¬ IsIsoPerm X q1.2 q2.2 cur := by
          by_contra h; simp only [h, ↓reduceIte] at hcond_2; exact hcond_2 rfl
        have hstep_spec := odoNextModel_spec hcur_val
        have hmeas_dec : (if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0) <
            (if more = 1 then bs.prod - odoVal cur bs else 0) := by
          cases hm_b : (odoNextModel cur bs).1 with
          | true => have hv_eq := hstep_spec.2.2.1 hm_b; simp only [↓reduceIte, hmore1, hv_eq]; wr_omega
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, hmore1]; wr_omega
        have hcred_dec : (if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0) * stepC ≤
            (bs.prod - odoVal cur bs - 1) * stepC := by
          cases hm_b : (odoNextModel cur bs).1 with
          | true =>
            have hv_eq := hstep_spec.2.2.1 hm_b
            simp only [↓reduceIte, hv_eq]
            have : bs.prod - (odoVal cur bs + 1) = bs.prod - odoVal cur bs - 1 := by wr_omega
            rw [this]
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, Nat.zero_mul]; exact Nat.zero_le _
        have hcred_dec' : ((if (if (odoNextModel cur bs).1 then 1 else 0) = 1 then bs.prod - odoVal (odoNextModel cur bs).2 bs else 0 : ℕ) : ℤ) * (stepC : ℤ) ≤
            ((bs.prod - odoVal cur bs - 1 : ℕ) : ℤ) * (stepC : ℤ) := by exact_mod_cast hcred_dec
        have hinv_next : ClFixBndIsoInv X q1.2 q2.2 bs (if (odoNextModel cur bs).1 then 1 else 0) found (odoNextModel cur bs).2 := by
          rw [ClFixBndIsoInv_def]
          refine ⟨by split_ifs <;> wr_omega, hfound_le, hstep_spec.1, fun hf => by wr_omega, fun _ h1 => ?_, fun _ h0 => ?_⟩
          · have htrue : (odoNextModel cur bs).1 = true := by
              cases hm_b : (odoNextModel cur bs).1 <;> simp [hm_b] at h1 ⊢
            rw [hstep_spec.2.2.1 htrue]
            intro π hπ hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact hpre π hπ hlt'
            · have := odoVal_injective hπ hcur_val heq; subst this; exact hnot_cur
          · have hfalse : (odoNextModel cur bs).1 = false := by
              cases hm_b : (odoNextModel cur bs).1 <;> simp [hm_b] at h0 ⊢
            have hprod_eq := (hstep_spec.2.2.2 hfalse).2
            intro π hπ
            have hlt_p : odoVal π bs < bs.prod := odoVal_lt_prod hπ
            rw [← hprod_eq] at hlt_p
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_p with hlt' | heq
            · exact hpre π hπ hlt'
            · have := odoVal_injective hπ hcur_val heq; subst this; exact hnot_cur
        sep_step -- more := odoP(ppi, pbounds, r)
        subst more_1
        rw [hcur_len, hmore1]; simp only [↓reduceIte]
        wr_linarith
    · rw [ClFixBndIsoInv_def] at hinv
      rcases hinv with ⟨_, hfound_le, hcur_val, hf1, _, hf0_0⟩
      have hcur_len : cur.length = y1.length := by rw [hcur_val.1, hbs_len]
      have hpos1_len : pos1.length = (X.sort (· ≤ ·)).length + y1.length := by simp [pos1]
      have hpos2_len : pos2.length = (X.sort (· ≤ ·)).length + y2.length := by simp [pos2]
      sep_apply (Assn.list_le_block (a := pscr) (show y1.length = y1.length from rfl))
      sep_apply (Assn.list_le_block (a := pscr + M) (show y2.length = y2.length from rfl))
      sep_apply (Assn.list_le_block (a := pscr + M + M) hpos1_len)
      sep_apply (Assn.list_le_block (a := pscr + M + M + M) hpos2_len)
      sep_apply (Assn.list_le_block (a := pscr + M + M + M + M) hbs_len)
      sep_apply (Assn.list_le_block (a := pscr + M + M + M + M + M) hcur_len)
      sep_apply (block_prefix_split_cl pscr y1.length M hr_le_M).symm
      sep_apply (block_prefix_split_cl (pscr + M) y2.length M (by wr_omega)).symm
      sep_apply (block_prefix_split_cl (pscr + M + M) ((X.sort (· ≤ ·)).length + y1.length) M (by wr_omega)).symm
      sep_apply (block_prefix_split_cl (pscr + M + M + M) ((X.sort (· ≤ ·)).length + y2.length) M (by wr_omega)).symm
      sep_apply (block_prefix_split_cl (pscr + M + M + M + M) y1.length M hr_le_M).symm
      sep_apply (block_prefix_split_cl (pscr + M + M + M + M + M) y1.length M hr_le_M).symm
      sep_apply hsplit_scr.symm
      sep_apply (assn_encodeClEntry_split p1 hcard1).symm
      sep_apply (assn_encodeClEntry_split p2 hcard2).symm
      have hret : found = if FixBndIso X q1.2 q2.2 then 1 else 0 := by
        rw [fixBndIso_iff_exists_isIsoPerm hv1.2.1 hv2.2.1]
        by_cases hf : found = 1
        · obtain ⟨_, π, hπ⟩ := hf1 hf
          have hex : q1.2.verts.card = q2.2.verts.card ∧ ∃ π, IsIsoPerm X q1.2 q2.2 π := ⟨hcard_eq, π, hπ⟩
          simp [hf, hex]
        · have hf0 : found = 0 := by wr_omega
          have hno : ¬ (q1.2.verts.card = q2.2.verts.card ∧ ∃ π, IsIsoPerm X q1.2 q2.2 π) := by
            rintro ⟨_, π, hπ⟩
            have hval_bs : OdoValid π bs := by rw [← hbs_def, hy1_eq]; exact hπ.1
            exact hf0_0 hf0 rfl π hval_bs hπ
          simp only [hf0, hno, ↓reduceIte]
      sep_step -- return found
    · rw [show List.replicate y1.length 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero]
      simp only [↓reduceIte, Nat.sub_zero]
      have hmul : (bs.prod : ℤ) * (stepC : ℤ) ≤ (((c + 1) ^ c : ℕ) : ℤ) * (stepC : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right stepC hprod_le
      rw [← hsc_def] at hmul ⊢
      dsimp only [M] at hTdiff1 hTdiff2 hTbp1 hTbp2 hTfill1 hTfill2 hmul ⊢
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hmul ⊢
      wr_linarith
    · rw [ClFixBndIsoInv_def]
      refine ⟨by wr_omega, by wr_omega,
        ⟨by simp [hbs_len], fun k hk => by simp [hbs_pos _ (List.getElem_mem (by rw [hbs_len]; simpa using hk))]⟩,
        fun hf => by wr_omega, fun _ _ π _ hlt => ?_, fun _ h0 => by wr_omega⟩
      rw [show List.replicate y1.length 0 = List.replicate bs.length 0 by rw [hbs_len], odoVal_replicate_zero] at hlt
      wr_omega
  · have hnot : ¬ FixBndIso X q1.2 q2.2 := fun h => hcond (fixBndIso_card_verts h)
    have hret : (0 : ℕ) = if FixBndIso X q1.2 q2.2 then 1 else 0 := by simp [hnot]
    sep_step -- return 0

/-! ### 7. Composed Deterministic Core Module `clCoreMod` -/

/-- Core Word-RAM module for the closure automaton `R_{c,ℓ}`. -/
def clCoreMod : Module String :=
  ⟨[
    ("clIdxOf", fun _ => clIdxOf),
    ("clSortedDiff", fun i => clSortedDiff (i "clIdxOf")),
    ("clSortedUnion2", fun _ => clSortedUnion2),
    ("clListLexLe", fun _ => clListLexLe),
    ("clCandLe", fun i => clCandLe (i "clSortedDiff") (i "clListLexLe")),
    ("clBuildPos", fun i => clBuildPos (i "clIdxOf")),
    ("clCheckNodup", fun i => clCheckNodup (i "clIdxOf")),
    ("clCheckIsoRow", fun _ => clCheckIsoRow),
    ("clCheckIsoPerm", fun i => clCheckIsoPerm (i "clCheckNodup") (i "clCheckIsoRow")),
    ("clFixBndIso", fun i => clFixBndIso (i "fill") (i "clSortedDiff") (i "clBuildPos")
      (i "clCheckIsoPerm") (i "odoNext"))
  ]⟩

theorem clCoreMod_noRand : clCoreMod.NoRand := by
  wram_no_rand

end ClCoreProcs

end MinorDecomp.Dyn
