module

public import MinorDecomp.Society.CylMath1
public import MinorDecomp.Society.LiftAlgoBridge
public import MinorDecomp.Wram.Induced
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Word-RAM vertex-permutation and relabeling routines

This file implements and verifies the linear-time word-RAM relabeling routines used by **Lemma 8.1
(`Cylinder`)** of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. `buildVertPerm`: given a mark array `M` of length `n` (representing a bag `R` or `B`), builds
   a bijection `(perm, inv)` on `{0, …, n - 1}` mapping marked vertices in increasing order onto
   `{0, …, |R| - 1}` (agreeing with `Wram.subNewId (Wram.markPred M)` and `Wram.inducedOrigV`) and
   unmarked vertices in increasing order onto `{|R|, …, n - 1}`, returning `|R|`.
2. `relabelArr`: maps each entry of an array `xs` through `perm` into `dst`.
3. `relabelGraphWram`: writes `(relabelGraph perm G).encode` from `G.encode` and `perm`.
4. `relabelLab`, `relabelCells`, `relabelRenditionWram`: writes `(relabelRendition perm R).encode`
   from `R.encode` and `perm` in linear time `O(R.encode.length + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Section 1: Pure model of `buildVertPerm` -/

/-- Marked-vertex indices of `M` in increasing order: `{i < r | M[i] ≠ 0}`. -/
def markedIdxPrefix (M : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).filter fun i => decide (M.getD i 0 ≠ 0)

/-- Unmarked-vertex indices of `M` in increasing order: `{i < r | M[i] = 0}`. -/
def unmarkedIdxPrefix (M : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).filter fun i => decide (M.getD i 0 = 0)

private lemma markedIdxPrefix_succ (M : List ℕ) (r : ℕ) :
    markedIdxPrefix M (r + 1) =
      if M.getD r 0 ≠ 0 then markedIdxPrefix M r ++ [r] else markedIdxPrefix M r := by
  unfold markedIdxPrefix
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 <;> simp_all

private lemma unmarkedIdxPrefix_succ (M : List ℕ) (r : ℕ) :
    unmarkedIdxPrefix M (r + 1) =
      if M.getD r 0 = 0 then unmarkedIdxPrefix M r ++ [r] else unmarkedIdxPrefix M r := by
  unfold unmarkedIdxPrefix
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 <;> simp_all

private lemma marked_add_unmarked_length (M : List ℕ) (k : ℕ) :
    (markedIdxPrefix M k).length + (unmarkedIdxPrefix M k).length = k := by
  induction k with
  | zero => simp [markedIdxPrefix, unmarkedIdxPrefix]
  | succ k ih =>
    rw [markedIdxPrefix_succ, unmarkedIdxPrefix_succ]
    split_ifs <;> (try simp) <;> wr_omega

private lemma unmarkedIdxPrefix_length_mono (M : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (unmarkedIdxPrefix M a).length ≤ (unmarkedIdxPrefix M b).length := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [unmarkedIdxPrefix_succ]
    split_ifs
    · simp; wr_omega
    · wr_omega

/-- Pass-1 stepwise state `(perm, inv, cnt)` of `buildVertPerm` over `i = 0, …, r - 1`. -/
def permPass1 (M : List ℕ) (n : ℕ) : ℕ → List ℕ × List ℕ × ℕ
  | 0 => (List.replicate n 0, List.replicate n 0, 0)
  | r + 1 =>
    let st := permPass1 M n r
    if M.getD r 0 ≠ 0 then
      (st.1.set r st.2.2, st.2.1.set st.2.2 r, st.2.2 + 1)
    else st

/-- Pass-2 stepwise state `(perm, inv, cnt)` of `buildVertPerm` over `i = 0, …, r - 1`, starting from
the pass-1 result at `n`. -/
def permPass2 (M : List ℕ) (n : ℕ) : ℕ → List ℕ × List ℕ × ℕ
  | 0 => permPass1 M n n
  | r + 1 =>
    let st := permPass2 M n r
    if M.getD r 0 = 0 then
      (st.1.set r st.2.2, st.2.1.set st.2.2 r, st.2.2 + 1)
    else st

/-- Final forward permutation array produced by `buildVertPerm`. -/
def buildPermArr (M : List ℕ) (n : ℕ) : List ℕ := (permPass2 M n n).1

/-- Final inverse permutation array produced by `buildVertPerm`. -/
def buildInvArr (M : List ℕ) (n : ℕ) : List ℕ := (permPass2 M n n).2.1

/-- Number of marked vertices returned by `buildVertPerm`. -/
def buildPermCount (M : List ℕ) (n : ℕ) : ℕ := (permPass1 M n n).2.2

theorem permPass1_spec (M : List ℕ) (n r : ℕ) (hr : r ≤ n) :
    let st := permPass1 M n r
    let mk := markedIdxPrefix M r
    st.1.length = n ∧ st.2.1.length = n ∧ st.2.2 = mk.length ∧ mk.length ≤ r ∧
    (∀ j < mk.length, st.2.1.getD j 0 = mk.getD j 0) ∧
    (∀ v < r, M.getD v 0 ≠ 0 →
      st.1.getD v 0 < mk.length ∧ mk.getD (st.1.getD v 0) 0 = v) ∧
    (∀ v < n, (v ≥ r ∨ M.getD v 0 = 0) → st.1.getD v 0 = 0) := by
  induction r with
  | zero =>
    refine ⟨by simp [permPass1], by simp [permPass1], by simp [permPass1, markedIdxPrefix],
      by simp [markedIdxPrefix], fun _ h => by simp [markedIdxPrefix] at h,
      fun _ h => by wr_omega, fun v hv _ => by simp [permPass1, hv]⟩
  | succ r ih =>
    obtain ⟨hp_len, hi_len, hcnt, hmk_le, hinv, hperm, hzero⟩ := ih (by wr_omega)
    rw [permPass1]
    dsimp only
    by_cases h : M.getD r 0 ≠ 0
    · rw [ite_eq_left_iff.mpr (fun hc => (hc h).elim)]
      have hmk_eq : markedIdxPrefix M (r + 1) = markedIdxPrefix M r ++ [r] := by
        rw [markedIdxPrefix_succ]; exact ite_eq_left_iff.mpr (fun hc => (hc h).elim)
      have hlen_mk' : (markedIdxPrefix M (r + 1)).length = (markedIdxPrefix M r).length + 1 := by
        rw [hmk_eq, List.length_append, List.length_singleton]
      refine ⟨by simp [hp_len], by simp [hi_len], by dsimp only; wr_omega, by wr_omega, ?_, ?_, ?_⟩
      · intro j hj
        rw [List.getD_eq_getElem _ _ (by simp [hi_len]; wr_omega), List.getElem_set]
        split_ifs with hEq
        · have h0 : j - (markedIdxPrefix M r).length = 0 := by wr_omega
          rw [hmk_eq, List.getD_eq_getElem _ 0 (by rw [List.length_append, List.length_singleton]; wr_omega),
            List.getElem_append_right (by wr_omega)]
          simp only [h0, List.getElem_singleton]
        · have hj' : j < (markedIdxPrefix M r).length := by wr_omega
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), hinv j hj']
          conv_rhs =>
            rw [hmk_eq, List.getD_eq_getElem _ 0 (by rw [List.length_append, List.length_singleton]; wr_omega),
              List.getElem_append_left hj', ← List.getD_eq_getElem _ 0 hj']
      · intro v hv hvM
        rw [List.getD_eq_getElem _ _ (by simp [hp_len]; wr_omega), List.getElem_set]
        split_ifs with hEq
        · subst hEq
          refine ⟨by wr_omega, ?_⟩
          rw [hmk_eq, List.getD_eq_getElem _ 0 (by rw [List.length_append, List.length_singleton]; wr_omega),
            List.getElem_append_right (by wr_omega)]
          have h0 : (permPass1 M n r).2.2 - (markedIdxPrefix M r).length = 0 := by wr_omega
          simp only [h0, List.getElem_singleton]
        · have hv' : v < r := by wr_omega
          obtain ⟨hlt, hget⟩ := hperm v hv' hvM
          rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
          refine ⟨by wr_omega, ?_⟩
          rw [hmk_eq, List.getD_eq_getElem _ 0 (by rw [List.length_append, List.length_singleton]; wr_omega),
            List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt, hget]
      · intro v hv hcond
        have hne : r ≠ v := fun hEq => hcond.elim (fun _ => by wr_omega) (fun hz => h (hEq ▸ hz))
        rw [List.getD_eq_getElem _ _ (by dsimp only; simp [hp_len]; wr_omega), List.getElem_set]
        simp only [hne, ↓reduceIte]
        rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
        apply hzero v hv
        rcases hcond with hge | hz
        · exact Or.inl (by wr_omega)
        · exact Or.inr hz
    · rw [ite_eq_right_iff.mpr (fun hc => (h hc).elim)]
      have hmk_eq : markedIdxPrefix M (r + 1) = markedIdxPrefix M r := by
        rw [markedIdxPrefix_succ]; exact ite_eq_right_iff.mpr (fun hc => (h hc).elim)
      refine ⟨hp_len, hi_len, by rw [hmk_eq]; exact hcnt, by rw [hmk_eq]; wr_omega,
        fun j hj => by rw [hmk_eq] at hj ⊢; exact hinv j hj, ?_, ?_⟩
      · intro v hv hvM
        have hv' : v < r := by
          by_contra hge
          have : v = r := by wr_omega
          subst this; exact h hvM
        rw [hmk_eq]; exact hperm v hv' hvM
      · intro v hv hcond
        exact hzero v hv (by
          rcases hcond with hge | hz
          · exact Or.inl (by wr_omega)
          · exact Or.inr hz)

theorem permPass2_spec (M : List ℕ) (n r : ℕ) (hr : r ≤ n) :
    let st := permPass2 M n r
    let mk := markedIdxPrefix M n
    let un := unmarkedIdxPrefix M r
    st.1.length = n ∧ st.2.1.length = n ∧ st.2.2 = mk.length + un.length ∧
    mk.length + un.length ≤ n ∧
    (∀ j < mk.length, st.2.1.getD j 0 = mk.getD j 0) ∧
    (∀ j < un.length, st.2.1.getD (mk.length + j) 0 = un.getD j 0) ∧
    (∀ v < n, M.getD v 0 ≠ 0 →
      st.1.getD v 0 < mk.length ∧ mk.getD (st.1.getD v 0) 0 = v) ∧
    (∀ v < r, M.getD v 0 = 0 →
      mk.length ≤ st.1.getD v 0 ∧ st.1.getD v 0 < mk.length + un.length ∧
      un.getD (st.1.getD v 0 - mk.length) 0 = v) := by
  have hmk_un_le : ∀ k ≤ n, (markedIdxPrefix M n).length + (unmarkedIdxPrefix M k).length ≤ n := by
    intro k hk
    have h1 := unmarkedIdxPrefix_length_mono M hk
    have h2 := marked_add_unmarked_length M n
    wr_omega
  induction r with
  | zero =>
    obtain ⟨hp_len, hi_len, hcnt, hmk_le, hinv, hperm, _⟩ := permPass1_spec M n n le_rfl
    refine ⟨hp_len, hi_len, by simp [permPass2, unmarkedIdxPrefix, hcnt],
      by simp [unmarkedIdxPrefix]; exact hmk_le,
      hinv, fun _ h => by simp [unmarkedIdxPrefix] at h, hperm, fun _ h => by wr_omega⟩
  | succ r ih =>
    obtain ⟨hp_len, hi_len, hcnt, hsum_le, hinv1, hinv2, hperm1, hperm2⟩ := ih (by wr_omega)
    dsimp only [permPass2]
    by_cases h : M.getD r 0 = 0
    · simp only [h, ↓reduceIte]
      have hun_eq : unmarkedIdxPrefix M (r + 1) = unmarkedIdxPrefix M r ++ [r] := by
        rw [unmarkedIdxPrefix_succ]; simp only [h, ↓reduceIte]
      have hsum_le' : (markedIdxPrefix M n).length + (unmarkedIdxPrefix M (r + 1)).length ≤ n :=
        hmk_un_le (r + 1) hr
      have hlen_un' : (unmarkedIdxPrefix M (r + 1)).length = (unmarkedIdxPrefix M r).length + 1 := by
        rw [hun_eq, List.length_append, List.length_singleton]
      refine ⟨by simp [hp_len], by simp [hi_len], by wr_omega, hsum_le', ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hne : (permPass2 M n r).2.2 ≠ j := by wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [hi_len]; wr_omega), List.getElem_set]
        simp only [hne, ↓reduceIte]
        rw [← List.getD_eq_getElem _ _ (by wr_omega)]
        exact hinv1 j hj
      · intro j hj
        rw [List.getD_eq_getElem _ _ (by simp [hi_len]; wr_omega), List.getElem_set]
        split_ifs with hEq
        · rw [hun_eq, List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; wr_omega),
            List.getElem_append_right (by wr_omega)]
          have h0 : j - (unmarkedIdxPrefix M r).length = 0 := by wr_omega
          simp [h0]
        · have hj' : j < (unmarkedIdxPrefix M r).length := by wr_omega
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), hinv2 j hj']
          conv_rhs =>
            rw [hun_eq, List.getD_eq_getElem _ 0 (by rw [List.length_append, List.length_singleton]; wr_omega),
              List.getElem_append_left hj', ← List.getD_eq_getElem _ 0 hj']
      · intro v hv hvM
        have hne : r ≠ v := fun hEq => hvM (hEq ▸ h)
        rw [List.getD_eq_getElem _ _ (by simp [hp_len]; wr_omega), List.getElem_set]
        simp only [hne, ↓reduceIte]
        rw [← List.getD_eq_getElem _ _ (by wr_omega)]
        exact hperm1 v hv hvM
      · intro v hv hvM
        rw [List.getD_eq_getElem _ _ (by simp [hp_len]; wr_omega), List.getElem_set]
        split_ifs with hEq
        · subst hEq
          refine ⟨by wr_omega, by wr_omega, ?_⟩
          rw [hun_eq, List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; wr_omega),
            List.getElem_append_right (by wr_omega)]
          have h0 : (permPass2 M n r).2.2 - (markedIdxPrefix M n).length - (unmarkedIdxPrefix M r).length = 0 := by wr_omega
          simp [h0]
        · have hv' : v < r := by wr_omega
          obtain ⟨h1, h2, h3⟩ := hperm2 v hv' hvM
          rw [← List.getD_eq_getElem _ _ (by wr_omega)]
          refine ⟨h1, by wr_omega, ?_⟩
          have hlt_un : (permPass2 M n r).1.getD v 0 - (markedIdxPrefix M n).length < (unmarkedIdxPrefix M r).length := by
            wr_omega
          rw [hun_eq, List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; wr_omega),
            List.getElem_append_left hlt_un, ← List.getD_eq_getElem _ _ hlt_un, h3]
    · simp only [h, ↓reduceIte]
      have hun_eq : unmarkedIdxPrefix M (r + 1) = unmarkedIdxPrefix M r := by
        rw [unmarkedIdxPrefix_succ]; simp only [h, ↓reduceIte]
      refine ⟨hp_len, hi_len, by rw [hun_eq]; exact hcnt, by rw [hun_eq]; exact hsum_le,
        hinv1, fun j hj => by rw [hun_eq] at hj ⊢; exact hinv2 j hj, hperm1, ?_⟩
      intro v hv hvM
      have hv' : v < r := by
        by_contra hge
        have : v = r := by wr_omega
        subst this; exact h hvM
      rw [hun_eq]; exact hperm2 v hv' hvM

/-- `buildVertPerm` produces a valid vertex bijection on `{0, …, n - 1}` sending marked vertices onto
`{0, …, buildPermCount M n - 1}` in increasing order (matching `Wram.subNewId` and
`Wram.inducedOrigV`). -/
theorem buildPerm_isVertPerm (M : List ℕ) (n : ℕ) :
    let P := buildPermArr M n
    let Q := buildInvArr M n
    let nR := buildPermCount M n
    P.length = n ∧ Q.length = n ∧ nR ≤ n ∧
    IsVertPerm n (fun v => P.getD v 0) (fun v => Q.getD v 0) ∧
    (∀ v < n, M.getD v 0 ≠ 0 ↔ P.getD v 0 < nR) ∧
    (∀ v < n, M.getD v 0 ≠ 0 → P.getD v 0 = Wram.subNewId (Wram.markPred M) v) ∧
    (∀ G : Graph, G.n = n → ∀ i < nR, Q.getD i 0 = (Wram.inducedOrigV G M).getD i 0) := by
  obtain ⟨_, _, hnR_eq, hmk_le, _, _, _⟩ := permPass1_spec M n n le_rfl
  obtain ⟨hP_len, hQ_len, _, _, hinv1, hinv2, hperm1, hperm2⟩ := permPass2_spec M n n le_rfl
  have hsum := marked_add_unmarked_length M n
  dsimp only [buildPermArr, buildInvArr, buildPermCount]
  wr_set P := (permPass2 M n n).1
  wr_set Q := (permPass2 M n n).2.1
  wr_set nR := (permPass1 M n n).2.2
  have hP_lt : ∀ v < n, P.getD v 0 < n := fun v hv => by
    by_cases hM : M.getD v 0 ≠ 0
    · have := (hperm1 v hv hM).1; wr_omega
    · push Not at hM; have := (hperm2 v hv hM).2.1; wr_omega
  have hQ_lt : ∀ i < n, Q.getD i 0 < n := fun i hi => by
    by_cases hlt : i < (markedIdxPrefix M n).length
    · rw [hinv1 i hlt, List.getD_eq_getElem _ _ hlt]
      have hmem := List.getElem_mem hlt
      simp only [markedIdxPrefix, List.mem_filter, List.mem_range] at hmem
      exact hmem.1
    · have hj : i - (markedIdxPrefix M n).length < (unmarkedIdxPrefix M n).length := by wr_omega
      have hEq : (markedIdxPrefix M n).length + (i - (markedIdxPrefix M n).length) = i := by wr_omega
      rw [← hEq, hinv2 _ hj, List.getD_eq_getElem _ _ hj]
      have hmem := List.getElem_mem hj
      simp only [unmarkedIdxPrefix, List.mem_filter, List.mem_range] at hmem
      exact hmem.1
  have hQP : ∀ v < n, Q.getD (P.getD v 0) 0 = v := fun v hv => by
    by_cases hM : M.getD v 0 ≠ 0
    · obtain ⟨hlt, hget⟩ := hperm1 v hv hM
      rw [hinv1 _ hlt, hget]
    · push Not at hM
      obtain ⟨hge, hlt, hget⟩ := hperm2 v hv hM
      have hEq : (markedIdxPrefix M n).length + (P.getD v 0 - (markedIdxPrefix M n).length) = P.getD v 0 := by wr_omega
      rw [← hEq, hinv2 _ (by wr_omega), hget]
  have hPQ : ∀ i < n, P.getD (Q.getD i 0) 0 = i := fun i hi => by
    by_cases hlt : i < (markedIdxPrefix M n).length
    · have hqi := hinv1 i hlt
      have hmem : (markedIdxPrefix M n).getD i 0 ∈ markedIdxPrefix M n := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hmem' := hmem
      simp only [markedIdxPrefix, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem'
      obtain ⟨hP1, hget1⟩ := hperm1 ((markedIdxPrefix M n).getD i 0) hmem'.1 hmem'.2
      rw [hqi]
      have hnd : (markedIdxPrefix M n).Nodup := List.Nodup.filter _ List.nodup_range
      have hget1' : (markedIdxPrefix M n)[P.getD ((markedIdxPrefix M n).getD i 0) 0]'hP1 =
          (markedIdxPrefix M n)[i]'hlt := by
        rw [← List.getD_eq_getElem _ 0 hP1, ← List.getD_eq_getElem _ 0 hlt]; exact hget1
      exact (List.Nodup.getElem_inj_iff hnd).mp hget1'
    · have hj : i - (markedIdxPrefix M n).length < (unmarkedIdxPrefix M n).length := by wr_omega
      have hEq : (markedIdxPrefix M n).length + (i - (markedIdxPrefix M n).length) = i := by wr_omega
      have hqi : Q.getD i 0 = (unmarkedIdxPrefix M n).getD (i - (markedIdxPrefix M n).length) 0 := by
        have h := hinv2 (i - (markedIdxPrefix M n).length) hj
        rwa [hEq] at h
      have hmem : (unmarkedIdxPrefix M n).getD (i - (markedIdxPrefix M n).length) 0 ∈ unmarkedIdxPrefix M n := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hmem' := hmem
      simp only [unmarkedIdxPrefix, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem'
      obtain ⟨hge, hlt2, hget2⟩ := hperm2 ((unmarkedIdxPrefix M n).getD (i - (markedIdxPrefix M n).length) 0) hmem'.1 hmem'.2
      rw [hqi]
      have hnd : (unmarkedIdxPrefix M n).Nodup := List.Nodup.filter _ List.nodup_range
      have hlt2' : P.getD ((unmarkedIdxPrefix M n).getD (i - (markedIdxPrefix M n).length) 0) 0 -
          (markedIdxPrefix M n).length < (unmarkedIdxPrefix M n).length := by wr_omega
      have hget2' : (unmarkedIdxPrefix M n)[P.getD ((unmarkedIdxPrefix M n).getD (i - (markedIdxPrefix M n).length) 0) 0 -
          (markedIdxPrefix M n).length]'hlt2' =
          (unmarkedIdxPrefix M n)[i - (markedIdxPrefix M n).length]'hj := by
        rw [← List.getD_eq_getElem _ 0 hlt2', ← List.getD_eq_getElem _ 0 hj]; exact hget2
      have := (List.Nodup.getElem_inj_iff hnd).mp hget2'
      wr_omega
  have hmk_eq_sub : markedIdxPrefix M n = Wram.subOrigV n (Wram.markPred M) := rfl
  refine ⟨hP_len, hQ_len, by wr_omega, ⟨hP_lt, hQ_lt, hQP, hPQ⟩, ?_, ?_, ?_⟩
  · intro v hv
    constructor
    · intro hM; rw [hnR_eq]; exact (hperm1 v hv hM).1
    · intro hlt hzero
      have := (hperm2 v hv hzero).1
      wr_omega
  · intro v hv hM
    obtain ⟨hlt, hget⟩ := hperm1 v hv hM
    have hP : Wram.markPred M v = true := decide_eq_true hM
    have hsub_lt : Wram.subNewId (Wram.markPred M) v < (Wram.subOrigV n (Wram.markPred M)).length :=
      Wram.subNewId_lt hv hP
    have hsub_get : (Wram.subOrigV n (Wram.markPred M)).getD (Wram.subNewId (Wram.markPred M) v) 0 = v :=
      Wram.subOrigV_getD_subNewId hv hP
    rw [hmk_eq_sub] at hlt hget
    have hnd := Wram.subOrigV_nodup n (Wram.markPred M)
    rw [List.getD_eq_getElem _ _ hlt] at hget
    rw [List.getD_eq_getElem _ _ hsub_lt] at hsub_get
    exact (List.Nodup.getElem_inj_iff hnd).mp (hget.trans hsub_get.symm)
  · intro G hGn i hi
    rw [hnR_eq] at hi
    rw [hinv1 i hi, hmk_eq_sub, ← hGn]; rfl

/-! ## Section 2: `buildVertPerm` word-RAM procedure -/

/-- Build `(perm, inv)` on `{0, …, n - 1}` from mark array `mb`, returning the marked count `nR`. -/
wram_def buildVertPerm (mb, n, perm, inv) {
  cnt := 0
  for i in 0 .. n {
    if 0 < mem[mb + i] {
      mem[perm + i] := cnt
      mem[inv + cnt] := i
      cnt := cnt + 1
    }
  }
  nR := cnt
  for i in 0 .. n {
    if mem[mb + i] == 0 {
      mem[perm + i] := cnt
      mem[inv + cnt] := i
      cnt := cnt + 1
    }
  }
  return nR
}

def buildVertPermSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun M args => ⨆ (mb : ℕ) (perm : ℕ) (inv : ℕ),
    ⌜args = [mb, M.length, perm, inv] ∧ M.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list mb M * Assn.free perm M.length * Assn.free inv M.length
  post := fun M args v => ⨆ (mb : ℕ) (perm : ℕ) (inv : ℕ),
    ⌜args = [mb, M.length, perm, inv] ∧ v = buildPermCount M M.length⌝ *
    Assn.list mb M *
    Assn.list perm (buildPermArr M M.length) *
    Assn.list inv (buildInvArr M M.length)

theorem buildVertPerm_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildVertPerm) :
    Meets w p f ((buildVertPermSpec w).withCost fun M _ => 130 * M.length + 80) := by
  sep_enter M with hlenw hw1
  wr_set n := M.length
  have hfreeP : Assn.free perm n = Assn.list perm (permPass1 M n 0).1 := rfl
  have hfreeI : Assn.free inv n = Assn.list inv (permPass1 M n 0).2.1 := rfl
  sep_apply hfreeP
  sep_apply hfreeI
  sep_step -- cnt := 0
  sep_for fun i =>
    ⟨[mb, n, perm, inv, (permPass1 M n i).2.2, i, 0], i ≤ n, 40 * (n - i) + 60 * n + 40,
      [Assn.list mb M, Assn.list perm (permPass1 M n i).1, Assn.list inv (permPass1 M n i).2.1]⟩
  · have hsp := permPass1_spec M n i (by wr_omega)
    have hsp' := permPass1_spec M n (i + 1) (by wr_omega)
    have hM_get : M[i]'hhi = M.getD i 0 := (List.getD_eq_getElem M 0 hhi).symm
    by_cases hM : M.getD i 0 ≠ 0
    · have hpos : 0 < M[i]'hhi := by wr_omega
      have hstep : permPass1 M n (i + 1) =
          ((permPass1 M n i).1.set i (permPass1 M n i).2.2,
           (permPass1 M n i).2.1.set (permPass1 M n i).2.2 i,
           (permPass1 M n i).2.2 + 1) := by
        rw [permPass1]; rw [ite_eq_left_iff]; intro hc; exact (hc hM).elim
      sep_run
    · push Not at hM
      have hz : ¬ (0 < M[i]'hhi) := by wr_omega
      have hstep : permPass1 M n (i + 1) = permPass1 M n i := by
        dsimp only [permPass1]; rw [ite_eq_right_iff]; intro hc; exact (hc hM).elim
      sep_run
  · sep_step -- nR := cnt
    sep_for fun i =>
      ⟨[mb, n, perm, inv, (permPass2 M n i).2.2, i, (permPass1 M n n).2.2],
        i ≤ n, 40 * (n - i) + 15,
        [Assn.list mb M, Assn.list perm (permPass2 M n i).1, Assn.list inv (permPass2 M n i).2.1]⟩
    · have hsp := permPass2_spec M n i (by wr_omega)
      have hsp' := permPass2_spec M n (i + 1) (by wr_omega)
      have hM_get : M[i]'hhi = M.getD i 0 := (List.getD_eq_getElem M 0 hhi).symm
      by_cases hM : M.getD i 0 = 0
      · have hz : M[i]'hhi = 0 := by wr_omega
        have hcnt_lt : (permPass2 M n i).2.2 < n := by
          have hs := unmarkedIdxPrefix_succ M i
          rw [ite_eq_left_iff.mpr (fun hc => (hc hM).elim)] at hs
          have hl := congrArg List.length hs
          simp only [List.length_append, List.length_singleton] at hl
          wr_omega
        have hstep : permPass2 M n (i + 1) =
            ((permPass2 M n i).1.set i (permPass2 M n i).2.2,
             (permPass2 M n i).2.1.set (permPass2 M n i).2.2 i,
             (permPass2 M n i).2.2 + 1) := by dsimp only [permPass2]; simp only [hM, ↓reduceIte]
        sep_run
      · have hne : M[i]'hhi ≠ 0 := by wr_omega
        have hstep : permPass2 M n (i + 1) = permPass2 M n i := by
          dsimp only [permPass2]; simp only [hM, ↓reduceIte]
        sep_run
    · sep_run

/-! ## Section 3: `relabelArr` and `relabelGraphWram` -/

/-- Map `dst[i] := perm[src[i]]` for `i = 0 .. len - 1`. -/
wram_def relabelArr (src, len, perm, dst) {
  for i in 0 .. len {
    mem[dst + i] := mem[perm + mem[src + i]]
  }
  return 0
}

def relabelArrSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, P) args => ⨆ (src : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [src, xs.length, perm, dst] ∧ (∀ x ∈ xs, x < P.length) ∧ 1 < 2 ^ w⌝ *
    Assn.list src xs * Assn.list perm P * Assn.free dst xs.length
  post := fun (xs, P) args v => ⨆ (src : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [src, xs.length, perm, dst] ∧ v = 0⌝ *
    Assn.list src xs * Assn.list perm P * Assn.list dst (xs.map fun x => P.getD x 0)

theorem relabelArr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some relabelArr) :
    Meets w p f ((relabelArrSpec w).withCost fun x _ => 40 * x.1.length + 30) := by
  sep_enter ⟨xs, P⟩ with hlt hw1
  sep_apply (show Assn.free dst xs.length = Assn.list dst (List.replicate xs.length 0) from rfl)
  sep_for fun i =>
    ⟨[src, xs.length, perm, dst, i], i ≤ xs.length, 25 * (xs.length - i) + 10,
      [Assn.list src xs, Assn.list perm P,
       Assn.list dst ((xs.map fun x => P.getD x 0).take i ++ (List.replicate xs.length 0).drop i)]⟩
  · have hx : xs[i]'hhi < P.length := hlt _ (List.getElem_mem hhi)
    sep_run
    exact set_take_append_drop (by simp [hhi]) (by rw [List.length_replicate, List.length_map])
      (by rw [List.getElem_map, List.getD_eq_getElem P 0 hx])
  · sep_apply (show Assn.list dst ((xs.map fun x => P.getD x 0).take xs.length ++
        (List.replicate xs.length 0).drop xs.length) =
        Assn.list dst (xs.map fun x => P.getD x 0) by
      rw [List.drop_of_length_le (by simp), List.append_nil, List.take_of_length_le (by simp)])
    sep_run

/-- Write `(relabelGraph (fun v => P.getD v 0) G).encode` at `outG`. -/
wram_def relabelGraphWram (relArrF : ℕ) (gPtr, perm, outG) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  mem[outG] := n
  mem[outG + 1] := m
  u := relArrF(gPtr + 2, m + m, perm, outG + 2)
  return 0
}

private lemma graph_encode_eq_edgeCells (G : Graph) :
    G.encode = G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2] := by
  rfl

private lemma relabelGraph_edgeCells (f : ℕ → ℕ) (G : Graph) :
    (relabelGraph f G).edges.flatMap (fun e => [e.1, e.2]) =
      (G.edges.flatMap fun e => [e.1, e.2]).map f := by
  simp only [relabelGraph, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun e _ => rfl

def relabelGraphSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, P) args => ⨆ (gPtr : ℕ) (perm : ℕ) (outG : ℕ),
    ⌜args = [gPtr, perm, outG] ∧ G.IsValid ∧ P.length = G.n ∧
      gPtr + G.encode.length < 2 ^ w ∧ outG + G.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.list perm P * Assn.free outG G.encode.length
  post := fun (G, P) args v => ⨆ (gPtr : ℕ) (perm : ℕ) (outG : ℕ),
    ⌜args = [gPtr, perm, outG] ∧ v = 0⌝ *
    Assn.list gPtr G.encode * Assn.list perm P *
    Assn.list outG (relabelGraph (fun x => P.getD x 0) G).encode

theorem relabelGraphWram_meets {w : ℕ} {p : Program} {f relArrF : ℕ}
    (hp : p.procs[f]? = some (relabelGraphWram relArrF))
    (hRel : Meets w p relArrF ((relabelArrSpec w).withCost fun x _ => 40 * x.1.length + 30)) :
    Meets w p f ((relabelGraphSpec w).withCost fun x _ => 110 * x.1.m + 100) := by
  sep_enter ⟨G, P⟩ with hG hPlen hgW hoW hw1
  wr_set ec := G.edges.flatMap fun e => [e.1, e.2]
  have hec_len : ec.length = G.m + G.m := by
    have := graph_encode_length G
    have h1 : G.encode = G.n :: G.m :: ec := rfl
    rw [h1] at this; simp at this; wr_omega
  have hg_split : Assn.list gPtr G.encode = (gPtr ↦ G.n) * (gPtr + 1 ↦ G.m) * Assn.list (gPtr + 2) ec := by
    rw [graph_encode_eq_edgeCells, Assn.list_cons, Assn.list_cons, mul_assoc]
  have ho_split : Assn.free outG G.encode.length =
      (outG ↦ 0) * (outG + 1 ↦ 0) * Assn.free (outG + 2) ec.length := by
    rw [graph_encode_length, show 2 + 2 * G.m = 2 + ec.length by wr_omega]
    change Assn.list outG (List.replicate (2 + ec.length) 0) = _
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
    change Assn.list outG [0, 0] * _ = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]; rfl
  have hlenG : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  have h2w : 2 < 2 ^ w := by wr_omega
  have hg2 : gPtr + 2 < 2 ^ w := by wr_omega
  have ho2 : outG + 2 < 2 ^ w := by wr_omega
  sep_apply hg_split
  sep_apply ho_split
  sep_step -- n := mem[gPtr]
  sep_step -- m := mem[gPtr + 1]
  sep_step -- mem[outG] := n
  sep_step -- mem[outG + 1] := m
  have hec_lt : ∀ x ∈ ec, x < P.length := by
    intro x hx
    simp only [ec, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨e, he, rfl | rfl⟩ := hx
    · rw [hPlen]; exact (hG e he).1
    · rw [hPlen]; exact (hG e he).2
  sep_step from (ec, P) -- u := relArrF(...)
  sep_apply hg_split.symm
  sep_apply (show (outG ↦ G.n) * (outG + 1 ↦ G.m) * Assn.list (outG + 2) (ec.map fun x => P.getD x 0) =
      Assn.list outG (relabelGraph (fun x => P.getD x 0) G).encode by
    rw [graph_encode_eq_edgeCells, relabelGraph_edgeCells, relabelGraph_n, relabelGraph_m,
      Assn.list_cons, Assn.list_cons, mul_assoc])
  sep_run

/-! ## Section 4: `relabelLab`, `relabelCells`, and `relabelRenditionWram` -/

/-- Relabel `rendLab R` through `perm`: `0` stays `0`, `v + 1` becomes `perm[v] + 1`. -/
wram_def relabelLab (src, F, perm, dst) {
  for i in 0 .. F {
    x := mem[src + i]
    if x == 0 {
      mem[dst + i] := 0
    } else {
      mem[dst + i] := mem[perm + (x - 1)] + 1
    }
    x := 0
  }
  return 0
}

def relabelLabSpec (w : ℕ) : Spec (Rendition × List ℕ) where
  pre := fun (R, P) args => ⨆ (src : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [src, R.map.F, perm, dst] ∧
      (∀ v, R.map.IsNode v → v < P.length) ∧
      (∀ u < P.length, P.getD u 0 + 1 < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
    Assn.list src (rendLab R) * Assn.list perm P * Assn.free dst R.map.F
  post := fun (R, P) args v => ⨆ (src : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [src, R.map.F, perm, dst] ∧ v = 0⌝ *
    Assn.list src (rendLab R) * Assn.list perm P *
    Assn.list dst (rendLab (relabelRendition (fun x => P.getD x 0) R))

theorem relabelLab_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some relabelLab) :
    Meets w p f ((relabelLabSpec w).withCost fun x _ => 65 * x.1.map.F + 40) := by
  sep_enter ⟨R, P⟩ with hnode hPw hw1
  wr_set F := R.map.F
  wr_set L1 := rendLab R
  wr_set L2 := rendLab (relabelRendition (fun x => P.getD x 0) R)
  have hL1_len : L1.length = F := rendLab_length R
  have hL2_len : L2.length = F := rendLab_length _
  sep_apply (show Assn.free dst F = Assn.list dst (List.replicate F 0) from rfl)
  sep_for fun i =>
    ⟨[src, F, perm, dst, i, 0], i ≤ F, 45 * (F - i) + 10,
      [Assn.list src L1, Assn.list perm P,
       Assn.list dst (L2.take i ++ (List.replicate F 0).drop i)]⟩
  · have hL1_i : L1.getD i 0 = match R.map.lab ⟨i, hhi⟩ with | some v => v + 1 | none => 0 :=
      rendLab_getD R ⟨i, hhi⟩
    have hL2_i : L2.getD i 0 = match (R.map.lab ⟨i, hhi⟩).map (fun x => P.getD x 0) with
        | some v => v + 1 | none => 0 :=
      rendLab_getD (relabelRendition (fun x => P.getD x 0) R) ⟨i, hhi⟩
    have hL1_ge : L1[i]'(by wr_omega) = L1.getD i 0 := (List.getD_eq_getElem L1 0 (by wr_omega)).symm
    have hL2_ge : L2[i]'(by wr_omega) = L2.getD i 0 := (List.getD_eq_getElem L2 0 (by wr_omega)).symm
    cases hlab : R.map.lab ⟨i, hhi⟩ with
    | none =>
      have hx0 : L1[i]'(by wr_omega) = 0 := by rw [hL1_ge, hL1_i, hlab]
      have hy0 : L2[i]'(by wr_omega) = 0 := by rw [hL2_ge, hL2_i, hlab]; rfl
      sep_run
      exact set_take_append_drop (by wr_omega) (by simp; wr_omega) hy0
    | some v =>
      have hx1 : L1[i]'(by wr_omega) = v + 1 := by rw [hL1_ge, hL1_i, hlab]
      have hv_lt : v < P.length := hnode v ⟨⟨i, hhi⟩, hlab⟩
      have hPv : P.getD v 0 + 1 < 2 ^ w := hPw v hv_lt
      have hPv' : P[v]'hv_lt + 1 < 2 ^ w := by rwa [List.getD_eq_getElem P 0 hv_lt] at hPv
      have hy1 : L2[i]'(by wr_omega) = P[v]'hv_lt + 1 := by
        rw [hL2_ge, hL2_i, hlab, Option.map_some, List.getD_eq_getElem P 0 hv_lt]
      sep_run
      · simpa [hx1] using hPv'
      · exact set_take_append_drop (by wr_omega) (by rw [List.length_replicate]; wr_omega) (by simpa [hx1] using hy1)
  · sep_apply (show Assn.list dst (L2.take F ++ (List.replicate F 0).drop F) = Assn.list dst L2 by
      rw [List.drop_of_length_le (by simp), List.append_nil, List.take_of_length_le (by wr_omega)])
    sep_run

/-- Relabel `cells.flatMap Cell.encode` in place into `dst`, returning the total words written. -/
wram_def relabelCells (relArrF copyF : ℕ) (src, numCells, perm, dst) {
  off := 0
  for i in 0 .. numCells {
    pLen := mem[src + off]
    mem[dst + off] := pLen
    u := relArrF(src + off + 1, pLen, perm, dst + off + 1)
    off := off + 1 + pLen
    vLen := mem[src + off]
    mem[dst + off] := vLen
    u := relArrF(src + off + 1, vLen, perm, dst + off + 1)
    off := off + 1 + vLen
    eLen := mem[src + off]
    mem[dst + off] := eLen
    u := copyF(src + off + 1, dst + off + 1, eLen)
    off := off + 1 + eLen
    mem[dst + off] := mem[src + off]
    off := off + 1
    pLen := 0
    vLen := 0
    eLen := 0
    u := 0
  }
  return off
}

private lemma relabelCell_encode_length (f : ℕ → ℕ) (c : Cell) :
    (relabelCell f c).encode.length = c.encode.length := by
  simp [relabelCell, Cell.encode, encList]

private lemma relabelCells_flatMap_length (f : ℕ → ℕ) (cs : List Cell) :
    ((cs.map (relabelCell f)).flatMap Cell.encode).length = (cs.flatMap Cell.encode).length := by
  induction cs with
  | nil => simp
  | cons c tl ih => simp [relabelCell_encode_length, ih]

private lemma cells_len_le_flatMap (cs : List Cell) :
    cs.length ≤ (cs.flatMap Cell.encode).length := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hc : 1 ≤ c.encode.length := by simp [Cell.encode, encList]
    wr_omega

def relabelCellsSpec (w : ℕ) : Spec (List Cell × List ℕ) where
  pre := fun (cs, P) args => ⨆ (src : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [src, cs.length, perm, dst] ∧
      (∀ c ∈ cs, (∀ v ∈ c.ports, v < P.length) ∧ (∀ v ∈ c.verts, v < P.length)) ∧
      src + (cs.flatMap Cell.encode).length < 2 ^ w ∧
      dst + (cs.flatMap Cell.encode).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src (cs.flatMap Cell.encode) * Assn.list perm P *
    Assn.free dst (cs.flatMap Cell.encode).length
  post := fun (cs, P) args v => ⨆ (src : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [src, cs.length, perm, dst] ∧ v = (cs.flatMap Cell.encode).length⌝ *
    Assn.list src (cs.flatMap Cell.encode) * Assn.list perm P *
    Assn.list dst ((cs.map (relabelCell fun x => P.getD x 0)).flatMap Cell.encode)

theorem relabelCells_meets {w : ℕ} {p : Program} {f relArrF copyF : ℕ}
    (hp : p.procs[f]? = some (relabelCells relArrF copyF))
    (hRel : Meets w p relArrF ((relabelArrSpec w).withCost fun x _ => 40 * x.1.length + 30))
    (hCopy : Meets w p copyF ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((relabelCellsSpec w).withCost fun x _ => 140 * (x.1.flatMap Cell.encode).length + 80) := by
  sep_enter ⟨cs, P⟩ with hbd hsrcW hdstW hw1
  wr_set g : ℕ → ℕ := fun x => P.getD x 0
  wr_set tot := (cs.flatMap Cell.encode).length
  have hclen_le : cs.length ≤ tot := cells_len_le_flatMap cs
  have hdrop0 : ((cs.drop 0).flatMap Cell.encode).length = tot := rfl
  have hcat : ∀ (a b : ℕ) (xs ys : List ℕ), b = a + xs.length →
      Assn.list a xs * Assn.list b ys = Assn.list a (xs ++ ys) := fun a b xs ys h => by
    subst h; exact (Assn.list_append a xs ys).symm
  have hpt : ∀ a v, (a ↦ v) = Assn.list a [v] := fun a v => by simp [Assn.list]
  sep_step -- off := 0
  sep_apply (show Assn.free dst tot =
      Assn.list dst (((cs.take 0).map (relabelCell g)).flatMap Cell.encode) *
      Assn.free (dst + ((cs.take 0).flatMap Cell.encode).length) ((cs.drop 0).flatMap Cell.encode).length by
    simp [tot])
  sep_for fun i =>
    let preL := (cs.take i).flatMap Cell.encode
    let sufL := (cs.drop i).flatMap Cell.encode
    let preR := ((cs.take i).map (relabelCell g)).flatMap Cell.encode
    ⟨[src, cs.length, perm, dst, preL.length, i, 0, 0, 0, 0], i ≤ cs.length,
      110 * sufL.length + 25,
      [Assn.list src (cs.flatMap Cell.encode), Assn.list perm P,
       Assn.list dst preR, Assn.free (dst + preL.length) sufL.length]⟩
  · wr_set c := cs[i]'hhi
    have hc_mem : c ∈ cs := List.getElem_mem hhi
    obtain ⟨hcp, hcv⟩ := hbd c hc_mem
    have hdrop_eq : cs.drop i = c :: cs.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have hsplit_cs : cs = cs.take i ++ c :: cs.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i cs, hdrop_eq]
    have htake_succ : cs.take (i + 1) = cs.take i ++ [c] := List.take_succ_eq_append_getElem hhi
    wr_set preL := (cs.take i).flatMap Cell.encode
    wr_set restL := (cs.drop (i + 1)).flatMap Cell.encode
    wr_set preR := ((cs.take i).map (relabelCell g)).flatMap Cell.encode
    have hpreR_len : preR.length = preL.length := relabelCells_flatMap_length g (cs.take i)
    have hflat_eq : cs.flatMap Cell.encode = preL ++ c.encode ++ restL := by
      conv_lhs => rw [hsplit_cs]
      simp [preL, restL, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hsuf_eq : (cs.drop i).flatMap Cell.encode = c.encode ++ restL := by
      rw [hdrop_eq, List.flatMap_cons]
    have hcel_parts : c.encode =
        [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
        [c.edges.length] ++ c.edges ++ [c.face] := by
      simp [Cell.encode, encList, List.append_assoc]
    have hlen_c : c.encode.length = 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length + 1 := by
      rw [hcel_parts]; simp; wr_omega
    have htot_eq : tot = preL.length + c.encode.length + restL.length := by
      change (cs.flatMap Cell.encode).length = _
      rw [hflat_eq, List.length_append, List.length_append]
    have hsuf_len : ((cs.drop i).flatMap Cell.encode).length = c.encode.length + restL.length := by
      rw [hsuf_eq, List.length_append]
    have hsrc_split : Assn.list src (cs.flatMap Cell.encode) =
        Assn.list src preL *
        (src + preL.length ↦ c.ports.length) *
        Assn.list (src + preL.length + 1) c.ports *
        (src + preL.length + 1 + c.ports.length ↦ c.verts.length) *
        Assn.list (src + preL.length + 1 + c.ports.length + 1) c.verts *
        (src + preL.length + 1 + c.ports.length + 1 + c.verts.length ↦ c.edges.length) *
        Assn.list (src + preL.length + 1 + c.ports.length + 1 + c.verts.length + 1) c.edges *
        (src + preL.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length ↦ c.face) *
        Assn.list (src + preL.length + c.encode.length) restL := by
      rw [hpt _ c.ports.length, hpt _ c.verts.length, hpt _ c.edges.length, hpt _ c.face,
        hcat src _ preL _ (by simp),
        hcat src _ _ c.ports (by simp; wr_omega),
        hcat src _ _ [c.verts.length] (by simp; wr_omega),
        hcat src _ _ c.verts (by simp; wr_omega),
        hcat src _ _ [c.edges.length] (by simp; wr_omega),
        hcat src _ _ c.edges (by simp; wr_omega),
        hcat src _ _ [c.face] (by simp; wr_omega),
        hcat src _ _ restL (by simp [hlen_c]; wr_omega),
        hflat_eq, hcel_parts]
      simp [List.append_assoc]
    have hfree_split : Assn.free (dst + preL.length) ((cs.drop i).flatMap Cell.encode).length =
        (dst + preL.length ↦ 0) *
        Assn.free (dst + preL.length + 1) c.ports.length *
        (dst + preL.length + 1 + c.ports.length ↦ 0) *
        Assn.free (dst + preL.length + 1 + c.ports.length + 1) c.verts.length *
        (dst + preL.length + 1 + c.ports.length + 1 + c.verts.length ↦ 0) *
        Assn.list (dst + preL.length + 1 + c.ports.length + 1 + c.verts.length + 1) (List.replicate c.edges.length 0) *
        (dst + preL.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length ↦ 0) *
        Assn.free (dst + preL.length + c.encode.length) restL.length := by
      have hfr : ∀ a k, Assn.free a k = Assn.list a (List.replicate k 0) := fun _ _ => rfl
      rw [hpt _ 0, hfr _ c.ports.length, hpt _ 0, hfr _ c.verts.length, hpt _ 0, hpt _ 0, hfr _ restL.length,
        hcat (dst + preL.length) _ [0] _ (by simp),
        hcat (dst + preL.length) _ _ [0] (by simp; wr_omega),
        hcat (dst + preL.length) _ _ (List.replicate c.verts.length 0) (by simp; wr_omega),
        hcat (dst + preL.length) _ _ [0] (by simp; wr_omega),
        hcat (dst + preL.length) _ _ (List.replicate c.edges.length 0) (by simp; wr_omega),
        hcat (dst + preL.length) _ _ [0] (by simp; wr_omega),
        hcat (dst + preL.length) _ _ (List.replicate restL.length 0) (by simp [hlen_c]; wr_omega)]
      change Assn.list (dst + preL.length) (List.replicate ((cs.drop i).flatMap Cell.encode).length 0) = _
      congr 1
      rw [hsuf_eq, List.length_append, hlen_c]
      simp only [List.replicate_add, List.replicate_one, List.append_assoc]
    sep_apply hsrc_split
    sep_apply hfree_split
    sep_step -- pLen
    sep_step -- mem[dst + off] := pLen
    sep_step from (c.ports, P) -- relArrF terminals
    sep_step -- off
    sep_step -- vLen
    sep_step -- mem[dst + off] := vLen
    sep_step from (c.verts, P) -- relArrF verts
    sep_step -- off
    sep_step -- eLen
    sep_step -- mem[dst + off] := eLen
    sep_step from (c.edges, List.replicate c.edges.length 0) -- copyF edges
    sep_step -- off
    sep_step -- face
    sep_step -- off
    sep_step -- pLen := 0
    sep_step -- vLen := 0
    sep_step -- eLen := 0
    have hdst_next :
        Assn.list dst preR *
        (dst + preL.length ↦ c.ports.length) *
        Assn.list (dst + preL.length + 1) (c.ports.map g) *
        (dst + preL.length + 1 + c.ports.length ↦ c.verts.length) *
        Assn.list (dst + preL.length + 1 + c.ports.length + 1) (c.verts.map g) *
        (dst + preL.length + 1 + c.ports.length + 1 + c.verts.length ↦ c.edges.length) *
        Assn.list (dst + preL.length + 1 + c.ports.length + 1 + c.verts.length + 1) c.edges *
        (dst + preL.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length ↦ c.face) =
        Assn.list dst (((cs.take (i + 1)).map (relabelCell g)).flatMap Cell.encode) := by
      rw [hpt _ c.ports.length, hpt _ c.verts.length, hpt _ c.edges.length, hpt _ c.face,
        hcat dst _ preR _ (by simp [hpreR_len]),
        hcat dst _ _ (c.ports.map g) (by simp [hpreR_len]; wr_omega),
        hcat dst _ _ [c.verts.length] (by simp [hpreR_len]; wr_omega),
        hcat dst _ _ (c.verts.map g) (by simp [hpreR_len]; wr_omega),
        hcat dst _ _ [c.edges.length] (by simp [hpreR_len]; wr_omega),
        hcat dst _ _ c.edges (by simp [hpreR_len]; wr_omega),
        hcat dst _ _ [c.face] (by simp [hpreR_len]; wr_omega),
        htake_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
      simp [preR, relabelCell, Cell.encode, encList, List.append_assoc]
    have hpre_next : ((cs.take (i + 1)).flatMap Cell.encode).length = preL.length + c.encode.length := by
      rw [htake_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    sep_apply hsrc_split.symm
    sep_apply hdst_next
    sep_run
  · have hdone_pre : ((cs.take cs.length).flatMap Cell.encode).length = tot := by simp [tot]
    have hdone_R : ((cs.take cs.length).map (relabelCell g)).flatMap Cell.encode =
        (cs.map (relabelCell g)).flatMap Cell.encode := by simp
    have hdone_suf : ((cs.drop cs.length).flatMap Cell.encode).length = 0 := by simp
    sep_run

/-- Write `(relabelRendition (fun v => P.getD v 0) R).encode` at `dst`, returning `R.encode.length`. -/
wram_def relabelRenditionWram (copyF relLabF relCellsF : ℕ) (rPtr, perm, dst) {
  F := mem[rPtr]
  mem[dst] := F
  F3 := F + F + F
  F4 := F3 + F
  u := copyF(rPtr + 1, dst + 1, F3)
  u := relLabF(rPtr + 1 + F3, F, perm, dst + 1 + F3)
  mem[dst + 1 + F4] := mem[rPtr + 1 + F4]
  numC := mem[rPtr + 2 + F4]
  mem[dst + 2 + F4] := numC
  cWords := relCellsF(rPtr + 3 + F4, numC, perm, dst + 3 + F4)
  mem[dst + 3 + F4 + cWords] := mem[rPtr + 3 + F4 + cWords]
  return 4 + F4 + cWords
}

def relabelRenditionSpec (w : ℕ) : Spec (Rendition × List ℕ) where
  pre := fun (R, P) args => ⨆ (rPtr : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [rPtr, perm, dst] ∧
      (∀ v, R.map.IsNode v → v < P.length) ∧
      (∀ c ∈ R.cells, (∀ v ∈ c.ports, v < P.length) ∧ (∀ v ∈ c.verts, v < P.length)) ∧
      (∀ u < P.length, P.getD u 0 + 1 < 2 ^ w) ∧
      rPtr + R.encode.length < 2 ^ w ∧
      dst + R.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list rPtr R.encode * Assn.list perm P * Assn.free dst R.encode.length
  post := fun (R, P) args v => ⨆ (rPtr : ℕ) (perm : ℕ) (dst : ℕ),
    ⌜args = [rPtr, perm, dst] ∧ v = R.encode.length⌝ *
    Assn.list rPtr R.encode * Assn.list perm P *
    Assn.list dst (relabelRendition (fun x => P.getD x 0) R).encode

theorem relabelRendition_encode_length (f : ℕ → ℕ) (R : Rendition) :
    (relabelRendition f R).encode.length = R.encode.length := by
  rw [rendition_encode_length_eq, rendition_encode_length_eq]
  simp only [relabelRendition, NodeMap.relabel, relabelCells_flatMap_length]

theorem relabelRenditionWram_meets {w : ℕ} {p : Program} {f copyF relLabF relCellsF : ℕ}
    (hp : p.procs[f]? = some (relabelRenditionWram copyF relLabF relCellsF))
    (hCopy : Meets w p copyF ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hLab : Meets w p relLabF ((relabelLabSpec w).withCost fun x _ => 65 * x.1.map.F + 40))
    (hCells : Meets w p relCellsF ((relabelCellsSpec w).withCost fun x _ => 140 * (x.1.flatMap Cell.encode).length + 80)) :
    Meets w p f ((relabelRenditionSpec w).withCost fun x _ => 150 * x.1.encode.length + 280) := by
  sep_enter ⟨R, P⟩ with hnode hcbd hPw hrW hdW hw1
  wr_set g : ℕ → ℕ := fun x => P.getD x 0
  wr_set F := R.map.F
  wr_set t012 := rendT0 R ++ rendT1 R ++ rendT2 R
  wr_set cEnc := R.cells.flatMap Cell.encode
  have ht012_len : t012.length = F + F + F := by
    simp [t012, rendT0_length, rendT1_length, rendT2_length, F]; wr_omega
  have hR_len : R.encode.length = 4 + 4 * F + cEnc.length := rendition_encode_length_eq R
  have hcat : ∀ (a b : ℕ) (xs ys : List ℕ), b = a + xs.length →
      Assn.list a xs * Assn.list b ys = Assn.list a (xs ++ ys) := fun a b xs ys h => by
    subst h; exact (Assn.list_append a xs ys).symm
  have hr_split : Assn.list rPtr R.encode =
      (rPtr ↦ F) * Assn.list (rPtr + 1) t012 *
      Assn.list (rPtr + 1 + (F + F + F)) (rendLab R) *
      (rPtr + 1 + (F + F + F + F) ↦ R.outer) *
      (rPtr + 2 + (F + F + F + F) ↦ R.cells.length) *
      Assn.list (rPtr + 3 + (F + F + F + F)) cEnc *
      (rPtr + 3 + (F + F + F + F) + cEnc.length ↦ R.center) := by
    have hpt : ∀ a v, (a ↦ v) = Assn.list a [v] := fun a v => by simp [Assn.list]
    rw [hpt rPtr F, hpt _ R.outer, hpt _ R.cells.length, hpt _ R.center,
      hcat rPtr _ [F] t012 (by simp),
      hcat rPtr _ _ (rendLab R) (by simp [ht012_len]; wr_omega),
      hcat rPtr _ _ [R.outer] (by simp [ht012_len, rendLab_length, F]; wr_omega),
      hcat rPtr _ _ [R.cells.length] (by simp [ht012_len, rendLab_length, F]; wr_omega),
      hcat rPtr _ _ cEnc (by simp [ht012_len, rendLab_length, F]; wr_omega),
      hcat rPtr _ _ [R.center] (by simp [ht012_len, rendLab_length, F]; wr_omega)]
    rw [rendition_encode_parts]; simp [t012, cEnc, F, List.append_assoc]
  have hd_split : Assn.free dst R.encode.length =
      (dst ↦ 0) * Assn.list (dst + 1) (List.replicate t012.length 0) *
      Assn.free (dst + 1 + (F + F + F)) F *
      (dst + 1 + (F + F + F + F) ↦ 0) *
      (dst + 2 + (F + F + F + F) ↦ 0) *
      Assn.free (dst + 3 + (F + F + F + F)) cEnc.length *
      (dst + 3 + (F + F + F + F) + cEnc.length ↦ 0) := by
    have hpt : ∀ a v, (a ↦ v) = Assn.list a [v] := fun a v => by simp [Assn.list]
    have hfr : ∀ a k, Assn.free a k = Assn.list a (List.replicate k 0) := fun _ _ => rfl
    rw [hpt dst 0, hfr _ F, hpt _ 0, hpt _ 0, hfr _ cEnc.length, hpt _ 0,
      hcat dst _ [0] _ (by simp),
      hcat dst _ _ (List.replicate F 0) (by simp [ht012_len]; wr_omega),
      hcat dst _ _ [0] (by simp [ht012_len, F]; wr_omega),
      hcat dst _ _ [0] (by simp [ht012_len, F]; wr_omega),
      hcat dst _ _ (List.replicate cEnc.length 0) (by simp [ht012_len, F]; wr_omega),
      hcat dst _ _ [0] (by simp [ht012_len, F]; wr_omega)]
    change Assn.list dst (List.replicate R.encode.length 0) = _
    congr 1
    rw [hR_len, show 4 + 4 * F + cEnc.length = 1 + t012.length + F + 1 + 1 + cEnc.length + 1 by wr_omega]
    simp only [List.replicate_add, List.replicate_one, List.append_assoc]
  sep_apply hr_split
  sep_apply hd_split
  sep_step -- F
  sep_step -- mem[dst] := F
  sep_step -- F3
  subst hF3
  sep_step -- F4
  subst hF4
  sep_step from (t012, List.replicate t012.length 0) -- copyF
  sep_step from (R, P) -- relLabF
  sep_step -- outer
  sep_step -- numC
  subst hnumC
  sep_step -- mem[dst + 2 + F4] := numC
  sep_step from (R.cells, P) -- relCellsF
  subst hcWords
  sep_step -- center
  have hdst_back :
      (dst ↦ F) * Assn.list (dst + 1) t012 *
      Assn.list (dst + 1 + (F + F + F)) (rendLab (relabelRendition g R)) *
      (dst + 1 + (F + F + F + F) ↦ R.outer) *
      (dst + 2 + (F + F + F + F) ↦ R.cells.length) *
      Assn.list (dst + 3 + (F + F + F + F)) ((R.cells.map (relabelCell g)).flatMap Cell.encode) *
      (dst + 3 + (F + F + F + F) + cEnc.length ↦ R.center) =
      Assn.list dst (relabelRendition g R).encode := by
    have hpt : ∀ a v, (a ↦ v) = Assn.list a [v] := fun a v => by simp [Assn.list]
    have hcl : ((R.cells.map (relabelCell g)).flatMap Cell.encode).length = cEnc.length :=
      relabelCells_flatMap_length g R.cells
    rw [hpt dst F, hpt _ R.outer, hpt _ R.cells.length, hpt _ R.center,
      hcat dst _ [F] t012 (by simp),
      hcat dst _ _ (rendLab (relabelRendition g R)) (by simp [ht012_len]; wr_omega),
      hcat dst _ _ [R.outer] (by simp [ht012_len, rendLab_length, relabelRendition, NodeMap.relabel, F]; wr_omega),
      hcat dst _ _ [R.cells.length] (by simp [ht012_len, rendLab_length, relabelRendition, NodeMap.relabel, F]; wr_omega),
      hcat dst _ _ ((R.cells.map (relabelCell g)).flatMap Cell.encode) (by simp [ht012_len, rendLab_length, relabelRendition, NodeMap.relabel, F]; wr_omega),
      hcat dst _ _ [R.center] (by simp [ht012_len, rendLab_length, relabelRendition, NodeMap.relabel, hcl, F]; wr_omega)]
    rw [rendition_encode_parts]
    simp [relabelRendition, NodeMap.relabel, rendT0, rendT1, rendT2, t012, F, List.append_assoc]
  have hR_len' : R.encode.length = 4 + 4 * F + (R.cells.flatMap Cell.encode).length := hR_len
  sep_apply hr_split.symm
  sep_apply hdst_back
  sep_run

end MinorDecomp
