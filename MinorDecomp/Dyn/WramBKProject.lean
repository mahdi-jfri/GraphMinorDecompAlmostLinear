module

public import MinorDecomp.Dyn.WramBKChecks
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Trunk Projection for the Bodlaender–Kloks Automaton (`[Dyn2023, Lemma A.3]`)

This file implements and verifies the deterministic `WordRAM` projection procedure `bkProject`
(computing `encodeBKState tw W (projectCharModel tw W (addCost ≠ 0) q B X' hX'_sub hq)` in flat
fixed-stride memory) and its composed module `bkProjectMod`, taking `tw` and `W` at run time with
fixed word size.

## Structure
* **Section 1:** Pure indicator-subsequence and buffer-level bridges relating flat arrays
  (`subIndicator W B X'`, `anc`, `term`, `trunk`, `crit`, `head`, `heads`, `headIdx`, `segPath`)
  to `stateTrunkData` (`BKTrunk.lean`) and `projectCharModel` (`WramBK.lean`).
* **Section 2:** Verified 1-loop trunk-marking procedures (`bkProjSubCard`, `bkProjIsTerm`,
  `bkProjMarkTerms`, `bkProjIsCommonAnc`, `bkProjAncCount`, `bkProjTrunkRoot`, `bkProjIsTrunk`,
  `bkProjMarkTrunk`, `bkProjTrunkDeg`, `bkProjMarkCrit`, `bkProjAlphaSubEq`, `bkProjMarkHeads`,
  `bkProjOrderHeads`).
* **Section 3:** Verified segment-walking and node-writing procedures (`bkProjSegHead`,
  `bkProjNextInSeg`, `bkProjWriteAlpha`, `bkProjAppendShifted`, `bkProjBuildRaw`,
  `bkProjWriteNode`, `bkProject`).
* **Section 4:** Composed deterministic module `bkProjectMod` (`bkProjectMod_noRand`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

namespace MinorDecomp.Dyn

/-! ## Section 1: Pure Indicator-Subsequence and Buffer-Level Trunk Bridges -/

section BKProjectMath

/-- Length-`(W + 1)` indicator array of `X' ⊆ B` inside the canonical sorted order of `B`:
entry `k` is `1` iff `k ∈ encodeBnd B X'`, else `0`. -/
def subIndicator (W : ℕ) (B X' : Finset ℕ) : List ℕ :=
  (List.finRange (W + 1)).map fun k => if k ∈ encodeBnd (W := W) B X' then 1 else 0

lemma subIndicator_length (W : ℕ) (B X' : Finset ℕ) :
    (subIndicator W B X').length = W + 1 := by
  simp [subIndicator]

lemma subIndicator_getElem (W : ℕ) (B X' : Finset ℕ) {k : ℕ} (hk : k < W + 1) :
    (subIndicator W B X')[k]'(by rw [subIndicator_length]; exact hk) =
      if (⟨k, hk⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) B X' then 1 else 0 := by
  simp [subIndicator]

lemma subIndicator_getD (W : ℕ) (B X' : Finset ℕ) {k : ℕ} (hk : k < W + 1) :
    (subIndicator W B X').getD k 0 =
      if (⟨k, hk⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) B X' then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [subIndicator_length]; exact hk)]
  exact subIndicator_getElem W B X' hk

lemma subIndicator_sum {W : ℕ} {B X' : Finset ℕ} (hB : B.card ≤ W + 1) (hsub : X' ⊆ B) :
    (subIndicator W B X').sum = X'.card := by
  unfold subIndicator
  rw [← Fin.sum_univ_def, Finset.sum_boole]
  simp only [Nat.cast_id]
  have hf : Finset.univ.filter (fun k : Fin (W + 1) => k ∈ encodeBnd (W := W) B X') =
      encodeBnd (W := W) B X' := by
    ext k; simp
  rw [hf, card_encodeBnd hB hsub]

lemma subIndicator_eq_one_iff {W : ℕ} {B X' : Finset ℕ} {k : ℕ} (hk : k < W + 1) :
    (subIndicator W B X').getD k 0 = 1 ↔
      ∃ h : k < (B.sort (· ≤ ·)).length, (B.sort (· ≤ ·))[k]'h ∈ X' := by
  rw [subIndicator_getD W B X' hk, ← mem_encodeBnd_iff (W := W) (i := ⟨k, hk⟩)]
  split_ifs with h <;> simp [h]

/-- Filtering `B.sort (· ≤ ·)` by membership in `X' ⊆ B` produces `X'.sort (· ≤ ·)`. -/
lemma filter_sort_eq_sort {B X' : Finset ℕ} (hsub : X' ⊆ B) :
    (B.sort (· ≤ ·)).filter (fun v => decide (v ∈ X')) = X'.sort (· ≤ ·) := by
  have hperm : ((B.sort (· ≤ ·)).filter (fun v => decide (v ∈ X'))).Perm (X'.sort (· ≤ ·)) := by
    have hnd1 : ((B.sort (· ≤ ·)).filter (fun v => decide (v ∈ X'))).Nodup :=
      (B.sort_nodup (· ≤ ·)).filter _
    have hnd2 : (X'.sort (· ≤ ·)).Nodup := X'.sort_nodup (· ≤ ·)
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro v
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨hsub hv, hv⟩⟩
  have hpw1 : ((B.sort (· ≤ ·)).filter (fun v => decide (v ∈ X'))).Pairwise (· ≤ ·) :=
    (B.pairwise_sort (· ≤ ·)).filter _
  have hpw2 : (X'.sort (· ≤ ·)).Pairwise (· ≤ ·) := X'.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2

/-- In any list `l` with predicate `p`, if `p l[k] = true`, then `(l.filter p)[(l.take k).countP p] = l[k]`. -/
private lemma filter_getElem_countP {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length) (hp : p (l[k]'hk) = true),
      ∃ hlt : ((l.take k).countP p) < (l.filter p).length,
        (l.filter p)[(l.take k).countP p]'hlt = l[k]'hk
  | [], _, hk, _ => by simp at hk
  | a :: as, 0, _, hp => by
    simp only [List.take_zero, List.countP_nil, List.getElem_cons_zero] at hp ⊢
    simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, List.getElem_cons_zero]
    exact ⟨Nat.zero_lt_succ _, trivial⟩
  | a :: as, k + 1, hk, hp => by
    simp only [List.getElem_cons_succ] at hp ⊢
    obtain ⟨hlt, heq⟩ := filter_getElem_countP p as k (by simp at hk; wr_omega) hp
    cases hpa : p a with
    | false =>
      simp only [List.take_succ_cons, List.countP_cons, List.filter_cons, hpa,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨hlt, heq⟩
    | true =>
      simp only [List.take_succ_cons, List.countP_cons, List.filter_cons, hpa, ↓reduceIte,
        List.length_cons]
      exact ⟨Nat.succ_lt_succ hlt, by simpa using heq⟩

/-- Conversely, every index `r < (l.filter p).length` comes from a unique `k < l.length` with
`p l[k] = true` and `(l.take k).countP p = r`. -/
private lemma exists_index_of_filter_getElem {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (r : ℕ) (hr : r < (l.filter p).length),
      ∃ (k : ℕ) (hk : k < l.length),
        p (l[k]'hk) = true ∧ (l.take k).countP p = r ∧ (l.filter p)[r]'hr = l[k]'hk
  | [], _, hr => by simp at hr
  | a :: as, r, hr => by
    cases hpa : p a with
    | false =>
      have hr' : r < (as.filter p).length := by simpa [List.filter_cons, hpa] using hr
      obtain ⟨k, hk, hpk, hcnt, hget⟩ := exists_index_of_filter_getElem p as r hr'
      refine ⟨k + 1, Nat.succ_lt_succ hk, hpk, ?_, ?_⟩
      · simp [List.take_succ_cons, List.countP_cons, hpa, hcnt]
      · simpa [List.filter_cons, hpa] using hget
    | true =>
      cases r with
      | zero =>
        refine ⟨0, Nat.zero_lt_succ _, hpa, rfl, ?_⟩
        simp [List.filter_cons, hpa]
      | succ r' =>
        have hr' : r' < (as.filter p).length := by
          have : r' + 1 < (a :: as.filter p).length := by simpa [List.filter_cons, hpa] using hr
          simp at this; wr_omega
        obtain ⟨k, hk, hpk, hcnt, hget⟩ := exists_index_of_filter_getElem p as r' hr'
        refine ⟨k + 1, Nat.succ_lt_succ hk, hpk, ?_, ?_⟩
        · simp [List.take_succ_cons, List.countP_cons, hpa, hcnt]
        · simpa [List.filter_cons, hpa] using hget

/-- Relating `((subIndicator W B X').take k).sum` to `((B.sort (· ≤ ·)).take k).countP (· ∈ X')`. -/
lemma subIndicator_take_sum_eq_countP {W : ℕ} {B X' : Finset ℕ} (hB : B.card ≤ W + 1)
    {k : ℕ} (hk : k ≤ B.card) :
    ((subIndicator W B X').take k).sum =
      ((B.sort (· ≤ ·)).take k).countP (fun v => decide (v ∈ X')) := by
  have hlenB : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  induction k with
  | zero => simp
  | succ k' ih =>
    have hk'W : k' < W + 1 := by wr_omega
    have hk'B : k' < (B.sort (· ≤ ·)).length := by wr_omega
    have htake_sub : ((subIndicator W B X').take (k' + 1)).sum =
        ((subIndicator W B X').take k').sum +
          (subIndicator W B X')[k']'(by rw [subIndicator_length]; exact hk'W) := by
      rw [List.take_succ_eq_append_getElem (by rw [subIndicator_length]; exact hk'W),
        List.sum_append, List.sum_singleton]
    have htake_B : ((B.sort (· ≤ ·)).take (k' + 1)).countP (fun v => decide (v ∈ X')) =
        ((B.sort (· ≤ ·)).take k').countP (fun v => decide (v ∈ X')) +
          if (B.sort (· ≤ ·))[k']'hk'B ∈ X' then 1 else 0 := by
      rw [List.take_succ_eq_append_getElem hk'B, List.countP_append, List.countP_singleton]
      by_cases hm : (B.sort (· ≤ ·))[k']'hk'B ∈ X' <;> simp [hm]
    rw [htake_sub, htake_B, ih (by wr_omega), subIndicator_getElem W B X' hk'W]
    congr 1
    by_cases hm : (B.sort (· ≤ ·))[k']'hk'B ∈ X'
    · have hin : (⟨k', hk'W⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) B X' :=
        mem_encodeBnd_iff.mpr ⟨hk'B, hm⟩
      simp [hm, hin]
    · have hnotin : (⟨k', hk'W⟩ : Fin (W + 1)) ∉ encodeBnd (W := W) B X' := by
        intro hin
        obtain ⟨_, hv⟩ := mem_encodeBnd_iff.mp hin
        exact hm hv
      simp [hm, hnotin]

/-- Exact rank bridge: when `k < B.card` has `(B.sort (· ≤ ·))[k] ∈ X'`, its rank in `X'.sort (· ≤ ·)`
is `r = ((subIndicator W B X').take k).sum`! -/
lemma subIndicator_rank_getElem {W : ℕ} {B X' : Finset ℕ} (hB : B.card ≤ W + 1) (hsub : X' ⊆ B)
    {k : ℕ} (hkB : k < (B.sort (· ≤ ·)).length) (hv : (B.sort (· ≤ ·))[k]'hkB ∈ X') :
    let r := ((subIndicator W B X').take k).sum
    ∃ hr : r < (X'.sort (· ≤ ·)).length,
      (X'.sort (· ≤ ·))[r]'hr = (B.sort (· ≤ ·))[k]'hkB := by
  have hk_le : k ≤ B.card := by rw [← Finset.length_sort (r := (· ≤ ·)) (s := B)]; wr_omega
  have hr_eq := subIndicator_take_sum_eq_countP (W := W) (X' := X') hB hk_le
  obtain ⟨hlt, heq⟩ := filter_getElem_countP (fun v => decide (v ∈ X')) (B.sort (· ≤ ·)) k hkB
    (by simp [hv])
  have hfs := filter_sort_eq_sort hsub
  generalize hL : (B.sort (· ≤ ·)).filter (fun v => decide (v ∈ X')) = L at hlt heq hfs
  subst hfs
  refine ⟨hr_eq.symm ▸ hlt, ?_⟩
  simpa [hr_eq] using heq

/-- Pure model of the single-pass alpha projection loop (`bkProjWriteAlpha`) for `k ≤ W + 1`:
writes `alpha[k]` at `((sub.take k).sum)` whenever `sub[k] = 1`. -/
def projAlphaList (buf sub : List ℕ) (tw W h k : ℕ) : List ℕ :=
  (List.range (W + 1)).map fun r =>
    if ∃ j < k, sub.getD j 0 = 1 ∧ ((sub.take j).sum) = r ∧
        buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1 then 1 else 0

lemma projAlphaList_length (buf sub : List ℕ) (tw W h k : ℕ) :
    (projAlphaList buf sub tw W h k).length = W + 1 := by
  simp [projAlphaList]

lemma projAlphaList_zero (buf sub : List ℕ) (tw W h : ℕ) :
    projAlphaList buf sub tw W h 0 = List.replicate (W + 1) 0 := by
  apply List.ext_getElem (by simp [projAlphaList])
  intro r hr1 hr2
  simp [projAlphaList]

/-- Monotonicity of prefix sums of `0/1` arrays: if `sub[j] = 1` and `j < k`, then
`(sub.take j).sum < (sub.take k).sum`. -/
lemma take_sum_lt_of_getD_one {sub : List ℕ} {j k : ℕ}
    (hjk : j < k) (hj : j < sub.length) (h1 : sub.getD j 0 = 1) :
    (sub.take j).sum < (sub.take k).sum := by
  have h1' : sub[j]'hj = 1 := by rwa [List.getD_eq_getElem _ _ hj] at h1
  have hsucc : (sub.take (j + 1)).sum = (sub.take j).sum + 1 := by
    rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton, h1']
  have hle : (sub.take (j + 1)).sum ≤ (sub.take k).sum := by
    have hsplit : sub.take k = sub.take (j + 1) ++ (sub.drop (j + 1)).take (k - (j + 1)) := by
      have := List.take_add (l := sub) (i := j + 1) (j := k - (j + 1))
      rwa [Nat.add_sub_of_le (by wr_omega)] at this
    rw [hsplit, List.sum_append]; wr_omega
  wr_omega

lemma projAlphaList_step_zero {buf sub : List ℕ} {tw W h k : ℕ}
    (h0 : sub.getD k 0 = 0) :
    projAlphaList buf sub tw W h (k + 1) = projAlphaList buf sub tw W h k := by
  apply List.ext_getElem (by simp [projAlphaList])
  intro r hr1 hr2
  simp only [projAlphaList, List.getElem_map, List.getElem_range]
  have hiff : (∃ j < k + 1, sub.getD j 0 = 1 ∧ (sub.take j).sum = r ∧
      buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1) ↔
      (∃ j < k, sub.getD j 0 = 1 ∧ (sub.take j).sum = r ∧
      buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1) := by
    constructor
    · rintro ⟨j, hj, hs1, hsum, ha1⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact ⟨j, hlt, hs1, hsum, ha1⟩
      · wr_omega
    · rintro ⟨j, hj, hs1, hsum, ha1⟩; exact ⟨j, by wr_omega, hs1, hsum, ha1⟩
  by_cases hp : ∃ j < k, sub.getD j 0 = 1 ∧ (sub.take j).sum = r ∧
      buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1
  · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]

lemma projAlphaList_step_one {buf sub : List ℕ} {tw W h k : ℕ}
    (hk : k < W + 1) (hsub_len : sub.length = W + 1) (hsub_01 : ∀ j < W + 1, sub.getD j 0 ≤ 1)
    (h1 : sub.getD k 0 = 1) (ha_01 : buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 ≤ 1) :
    (projAlphaList buf sub tw W h k).set ((sub.take k).sum)
      (buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0) =
      projAlphaList buf sub tw W h (k + 1) := by
  have hsum_le : (sub.take k).sum ≤ k := by
    have : ∀ t ≤ W + 1, (sub.take t).sum ≤ t := by
      intro t ht
      induction t with
      | zero => simp
      | succ t' ih =>
        rw [List.take_succ_eq_append_getElem (by wr_omega), List.sum_append, List.sum_singleton]
        have := hsub_01 t' (by wr_omega); rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
        have := ih (by wr_omega); wr_omega
    exact this k (by wr_omega)
  have hsum_lt : (sub.take k).sum < W + 1 := by wr_omega
  apply List.ext_getElem (by simp [projAlphaList])
  intro r hr1 hr2
  simp only [projAlphaList, List.length_map, List.length_range] at hr2
  by_cases hreq : r = (sub.take k).sum
  · subst hreq
    rw [List.getElem_set_self]
    simp only [projAlphaList, List.getElem_map, List.getElem_range]
    have hno_prev : ¬ ∃ j < k, sub.getD j 0 = 1 ∧ (sub.take j).sum = (sub.take k).sum ∧
        buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1 := by
      rintro ⟨j, hjk, hsj, hse, _⟩
      have := take_sum_lt_of_getD_one hjk (by wr_omega) hsj; wr_omega
    by_cases ha1 : buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 = 1
    · rw [ha1, ite_eq_left ⟨k, Nat.lt_succ_self k, h1, rfl, ha1⟩]
    · have ha0 : buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 = 0 := by wr_omega
      rw [ha0, ite_eq_right]
      rintro ⟨j, hjk, hsj, hse, haj⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | rfl
      · exact hno_prev ⟨j, hlt, hsj, hse, haj⟩
      · wr_omega
  · rw [List.getElem_set_ne (Ne.symm hreq)]
    simp only [projAlphaList, List.getElem_map, List.getElem_range]
    have hiff : (∃ j < k, sub.getD j 0 = 1 ∧ (sub.take j).sum = r ∧
        buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1) ↔
        (∃ j < k + 1, sub.getD j 0 = 1 ∧ (sub.take j).sum = r ∧
        buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1) := by
      constructor
      · rintro ⟨j, hj, hs, hse, ha⟩; exact ⟨j, by wr_omega, hs, hse, ha⟩
      · rintro ⟨j, hj, hs, hse, ha⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact ⟨j, hlt, hs, hse, ha⟩
        · exact absurd hse.symm hreq
    by_cases hp : ∃ j < k, sub.getD j 0 = 1 ∧ (sub.take j).sum = r ∧
        buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1
    · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]

/-- **Exact alpha-projection bridge:** `projAlphaList (encodeBKState tw W q) (subIndicator W B X') tw W h (W + 1)`
equals the canonical encoded alpha vector of `encodeBnd X' (decodeBnd B (q.2.alpha h) ∩ X')`! -/
theorem projAlphaList_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hB : B.card ≤ W + 1) (hsub : X' ⊆ B) (hq_alpha : ∀ i : Fin q.1.1, ∀ x ∈ q.2.alpha i, x.1 < B.card)
    {h : ℕ} (hh : h < q.1.1) :
    projAlphaList (encodeBKState tw W q) (subIndicator W B X') tw W h (W + 1) =
      (List.finRange (W + 1)).map (fun r =>
        if r ∈ encodeBnd (W := W) X' (decodeBnd B (q.2.alpha ⟨h, hh⟩) ∩ X') then 1 else 0) := by
  have hlen := encodeBKState_length tw W q
  have hBlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  apply List.ext_getElem (by simp [projAlphaList])
  intro r hr1 hr2
  have hrW : r < W + 1 := by simp [projAlphaList] at hr1; wr_omega
  simp only [projAlphaList, List.getElem_map, List.getElem_range, List.getElem_finRange]
  have hiff : (∃ j < W + 1, (subIndicator W B X').getD j 0 = 1 ∧
        ((subIndicator W B X').take j).sum = r ∧
        (encodeBKState tw W q).getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1) ↔
      (⟨r, hrW⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) X' (decodeBnd B (q.2.alpha ⟨h, hh⟩) ∩ X') := by
    constructor
    · rintro ⟨j, hjW, hsub1, hsum, ha1⟩
      obtain ⟨hjB, hvX'⟩ := (subIndicator_eq_one_iff hjW).mp hsub1
      have ha_mem : (⟨j, hjW⟩ : Fin (W + 1)) ∈ q.2.alpha ⟨h, hh⟩ := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := h) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
          encodeBKState_getElem_alpha tw W q hh hjW] at ha1
        by_contra hno; rw [ite_eq_right hno] at ha1; wr_omega
      obtain ⟨hr_lt, hget_eq⟩ := subIndicator_rank_getElem (W := W) hB hsub hjB hvX'
      generalize hr_def : ((subIndicator W B X').take j).sum = r' at hsum hr_lt hget_eq
      subst hsum
      refine mem_encodeBnd_iff.mpr ⟨hr_lt, Finset.mem_inter.mpr ⟨?_, hget_eq ▸ hvX'⟩⟩
      exact mem_decodeBnd_iff.mpr ⟨⟨j, hjW⟩, ha_mem, hjB, hget_eq.symm⟩
    · intro hmem
      obtain ⟨hr_lt, hv_inter⟩ := mem_encodeBnd_iff.mp hmem
      obtain ⟨hv_dec, hvX'⟩ := Finset.mem_inter.mp hv_inter
      have hr_filt : r < ((B.sort (· ≤ ·)).filter (fun v => decide (v ∈ X'))).length := by
        rwa [filter_sort_eq_sort hsub]
      obtain ⟨j, hjB, hpj, hcnt, hget_f⟩ :=
        exists_index_of_filter_getElem (fun v => decide (v ∈ X')) (B.sort (· ≤ ·)) r hr_filt
      have hjW : j < W + 1 := by wr_omega
      have hv_j : (B.sort (· ≤ ·))[j]'hjB ∈ X' := by simpa using hpj
      have hget_eq : (X'.sort (· ≤ ·))[r]'hr_lt = (B.sort (· ≤ ·))[j]'hjB := by
        simpa [filter_sort_eq_sort hsub] using hget_f
      obtain ⟨j', hj'_mem, hj'B, hj'_get⟩ := mem_decodeBnd_iff.mp hv_dec
      have hj'_eq : j'.1 = j := (List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp
        (hj'_get.trans hget_eq)
      have hj_mem : (⟨j, hjW⟩ : Fin (W + 1)) ∈ q.2.alpha ⟨h, hh⟩ := by
        have : (⟨j, hjW⟩ : Fin (W + 1)) = j' := Fin.ext hj'_eq.symm
        rwa [this]
      refine ⟨j, hjW, (subIndicator_eq_one_iff hjW).mpr ⟨hjB, hv_j⟩, ?_, ?_⟩
      · rw [subIndicator_take_sum_eq_countP hB (by wr_omega)]; exact hcnt
      · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := h) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
          encodeBKState_getElem_alpha tw W q hh hjW, ite_eq_left hj_mem]
  change (if ∃ j < W + 1, (subIndicator W B X').getD j 0 = 1 ∧
      ((subIndicator W B X').take j).sum = r ∧
      (encodeBKState tw W q).getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1 then 1 else 0) =
    if (⟨r, hrW⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) X' (decodeBnd B (q.2.alpha ⟨h, hh⟩) ∩ X') then 1 else 0
  by_cases hm : (⟨r, hrW⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) X' (decodeBnd B (q.2.alpha ⟨h, hh⟩) ∩ X')
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

/-- Pure model of the dropped-boundary-vertex count `delta` in `bkProjWriteAlpha`. -/
def projDeltaSum (buf sub : List ℕ) (tw W addCost h k : ℕ) : ℕ :=
  if addCost = 0 then 0
  else ((List.range k).map fun j =>
    if sub.getD j 0 = 0 ∧ buf.getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1 then 1 else 0).sum

lemma projDeltaSum_succ (buf sub : List ℕ) (tw W addCost h k : ℕ) :
    projDeltaSum buf sub tw W addCost h (k + 1) =
      projDeltaSum buf sub tw W addCost h k +
        if addCost ≠ 0 ∧ sub.getD k 0 = 0 ∧ buf.getD (1 + h * bkNodeWords tw W + 1 + k) 0 = 1
        then 1 else 0 := by
  unfold projDeltaSum
  by_cases ha : addCost = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, ne_eq, not_false_eq_true, true_and, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]

lemma projDeltaSum_le (buf sub : List ℕ) (tw W addCost h k : ℕ) :
    projDeltaSum buf sub tw W addCost h k ≤ k := by
  induction k with
  | zero => simp [projDeltaSum]
  | succ k' ih =>
    rw [projDeltaSum_succ]
    split_ifs <;> wr_omega

/-- **Exact delta bridge:** `projDeltaSum (encodeBKState tw W q) (subIndicator W B X') tw W addCost h (W + 1)`
equals `if addCost ≠ 0 then (decodeBnd B (q.2.alpha h) \ X').card else 0`! -/
theorem projDeltaSum_encodeBKState {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hB : B.card ≤ W + 1) (hsub : X' ⊆ B) (hq_alpha : ∀ i : Fin q.1.1, ∀ x ∈ q.2.alpha i, x.1 < B.card)
    (addCost : ℕ) {h : ℕ} (hh : h < q.1.1) :
    projDeltaSum (encodeBKState tw W q) (subIndicator W B X') tw W addCost h (W + 1) =
      if addCost ≠ 0 then (decodeBnd B (q.2.alpha ⟨h, hh⟩) \ X').card else 0 := by
  have hlen := encodeBKState_length tw W q
  by_cases ha0 : addCost = 0
  · simp [projDeltaSum, ha0]
  · simp only [projDeltaSum, ha0, ↓reduceIte, ne_eq, not_false_eq_true]
    have hsum_fin : ((List.range (W + 1)).map fun j =>
        if (subIndicator W B X').getD j 0 = 0 ∧
          (encodeBKState tw W q).getD (1 + h * bkNodeWords tw W + 1 + j) 0 = 1 then 1 else 0).sum =
        ∑ k : Fin (W + 1),
          if k ∉ encodeBnd (W := W) B X' ∧ k ∈ q.2.alpha ⟨h, hh⟩ then 1 else 0 := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      have hjW : j < W + 1 := by simp at hj1; wr_omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      rw [subIndicator_getD W B X' hjW,
        List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := h) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
        encodeBKState_getElem_alpha tw W q hh hjW]
      by_cases h1 : (⟨j, hjW⟩ : Fin (W + 1)) ∈ encodeBnd (W := W) B X' <;>
        by_cases h2 : (⟨j, hjW⟩ : Fin (W + 1)) ∈ q.2.alpha ⟨h, hh⟩ <;> simp [h1, h2]
    rw [hsum_fin, Finset.sum_boole]
    simp only [Nat.cast_id]
    have hfilter : (Finset.univ.filter fun k : Fin (W + 1) =>
        k ∉ encodeBnd (W := W) B X' ∧ k ∈ q.2.alpha ⟨h, hh⟩) =
        q.2.alpha ⟨h, hh⟩ \ encodeBnd (W := W) B X' := by
      ext k; simp [and_comm]
    rw [hfilter]
    have hdec_sdiff : decodeBnd B (q.2.alpha ⟨h, hh⟩ \ encodeBnd (W := W) B X') =
        decodeBnd B (q.2.alpha ⟨h, hh⟩) \ X' := by
      ext v
      simp only [Finset.mem_sdiff, mem_decodeBnd_iff]
      constructor
      · rintro ⟨i, ⟨hia, hnot⟩, hiB, rfl⟩
        refine ⟨⟨i, hia, hiB, rfl⟩, fun hvX' => hnot (mem_encodeBnd_iff.mpr ⟨hiB, hvX'⟩)⟩
      · rintro ⟨⟨i, hia, hiB, rfl⟩, hnotX'⟩
        refine ⟨i, ⟨hia, fun hmem => ?_⟩, hiB, rfl⟩
        obtain ⟨_, hv⟩ := mem_encodeBnd_iff.mp hmem
        exact hnotX' hv
    rw [← hdec_sdiff, card_decodeBnd (fun x hx => hq_alpha ⟨h, hh⟩ x (Finset.mem_sdiff.mp hx).1)]

/-- **Terminal-set bridge:** for a valid `q` on `B` and nonempty `X' ⊆ B`, `u ∈ (stateTrunkData ...).termSet`
iff `∃ k < W + 1, subIndicator W B X' [k] = 1 ∧ BufIsTop (encodeBKState tw W q) tw W k u`. -/
theorem mem_termSet_iff_bufIsTop {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hX'_ne : X'.Nonempty) (hq : q.IsValid B.card) (u : Fin q.1.1) :
    u ∈ (stateTrunkData q hX'_sub hX'_ne hq).termSet ↔
      ∃ k < W + 1, (subIndicator W B X').getD k 0 = 1 ∧
        BufIsTop (encodeBKState tw W q) tw W k u.1 := by
  have hB_le : B.card ≤ W + 1 := hq.1
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hX'_ne.mono hX'_sub)
  have hlen := encodeBKState_length tw W q
  have hBlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  let L := stateTrunkData q hX'_sub hX'_ne hq
  have hq2 := hq.2
  simp only [hB_ne, ↓reduceDIte] at hq2
  have htop_buf : ∀ (k : ℕ) (hkB : k < B.card),
      BufIsTop (encodeBKState tw W q) tw W k u.1 ↔
        (⟨k, by wr_omega⟩ ∈ q.2.alpha u ∧ ∀ p, q.2.parent u = some p → ⟨k, by wr_omega⟩ ∉ q.2.alpha p) := by
    intro k hkB
    unfold BufIsTop; dsimp only
    have hga : (encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W + 1 + k) 0 =
        if (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha u then 1 else 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_alpha tw W q u.2 (by wr_omega)
    have hgp : (encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W) 0 =
        match q.2.parent u with | none => 0 | some p => p.1 + 1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_par tw W q u.2
    rw [hga, hgp]
    cases hp : q.2.parent u with
    | none => by_cases hm : (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha u <;> simp [hm]
    | some p =>
      have hgpa : (encodeBKState tw W q).getD (1 + p.1 * bkNodeWords tw W + 1 + k) 0 =
          if (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha p then 1 else 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := p.1) (by have := q.1.2; have := p.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_alpha tw W q p.2 (by wr_omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel, hgpa]
      by_cases hm : (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha u <;>
        by_cases hmp : (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha p <;> simp [hm, hmp]
  rw [L.mem_termSet_iff]
  constructor
  · rintro ⟨v, hvX', hu_top⟩
    have hvB : v ∈ B := hX'_sub hvX'
    let k := (B.sort (· ≤ ·)).idxOf v
    have hk_len : k < (B.sort (· ≤ ·)).length :=
      List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hvB)
    have hkB : k < B.card := hBlen ▸ hk_len
    have hkW : k < W + 1 := by wr_omega
    have hget : (B.sort (· ≤ ·))[k]'hk_len = v := List.getElem_idxOf hk_len
    refine ⟨k, hkW, (subIndicator_eq_one_iff hkW).mpr ⟨hk_len, hget ▸ hvX'⟩, (htop_buf k hkB).mpr ?_⟩
    have hv_mem : v ∈ L.α u := hu_top ▸ L.topOf_mem v hvX'
    have hu_in_a : (⟨k, hkW⟩ : Fin (W + 1)) ∈ q.2.alpha u := by
      obtain ⟨j, hj_mem, hj_len, hj_get⟩ := mem_decodeBnd_iff.mp (Finset.mem_inter.mp hv_mem).1
      have hj_eq : j = ⟨k, hkW⟩ :=
        Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp (hj_get.trans hget.symm))
      exact hj_eq ▸ hj_mem
    refine ⟨hu_in_a, fun p hp hp_in => ?_⟩
    have hv_p : v ∈ L.α p := Finset.mem_inter.mpr ⟨mem_decodeBnd_iff.mpr ⟨⟨k, hkW⟩, hp_in, hk_len, hget⟩, hvX'⟩
    have hanc : L.T.Ancestor u p := hu_top ▸ L.topOf_ancestor v hvX' hv_p
    have hd1 := L.T.depth_le_of_ancestor hanc
    have hd2 := L.T.depth_eq_succ_of_parent (show L.T.parent u = some p from hp)
    wr_omega
  · rintro ⟨k, hkW, hsub1, htop⟩
    obtain ⟨hk_len, hvX'⟩ := (subIndicator_eq_one_iff hkW).mp hsub1
    have hkB : k < B.card := hBlen ▸ hk_len
    obtain ⟨hu_in, hnotp⟩ := (htop_buf k hkB).mp htop
    have hspec := (isTopNode_iff_parent_not_mem hq hB_ne (k := ⟨k, hkB⟩) u).mp ⟨hu_in, hnotp⟩
    let v := (B.sort (· ≤ ·))[k]'hk_len
    refine ⟨v, hvX', ?_⟩
    have hv_u : v ∈ L.α u :=
      Finset.mem_inter.mpr ⟨mem_decodeBnd_iff.mpr ⟨⟨k, hkW⟩, hu_in, hk_len, rfl⟩, hvX'⟩
    have h1 : L.T.Ancestor (L.topOf v hvX') u := L.topOf_ancestor v hvX' hv_u
    have hv_t : v ∈ L.α (L.topOf v hvX') := L.topOf_mem v hvX'
    have ht_in : (⟨k, hkW⟩ : Fin (W + 1)) ∈ q.2.alpha (L.topOf v hvX') := by
      obtain ⟨j, hj_mem, hj_len, hj_get⟩ := mem_decodeBnd_iff.mp (Finset.mem_inter.mp hv_t).1
      have hj_eq : j = ⟨k, hkW⟩ :=
        Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp hj_get)
      exact hj_eq ▸ hj_mem
    have h2 : L.T.Ancestor u (L.topOf v hvX') := hspec.2 (L.topOf v hvX') ht_in hq2.choose hq2.choose_spec.choose
    exact L.T.ancestor_antisymm h1 h2

/-- **Ancestor-count equals `depth + 1`:** in any `RootedTree (Fin m)`, the number of ancestors of
`u` is `T.depth u + 1`. -/
lemma ancCount_eq_depth_succ {m : ℕ} (T : RootedTree (Fin m)) (u : Fin m) :
    ((List.range m).map fun a => if h : a < m then (if T.Ancestor ⟨a, h⟩ u then 1 else 0) else 0).sum =
      T.depth u + 1 := by
  have hsum_fin : ((List.range m).map fun a =>
      if h : a < m then (if T.Ancestor ⟨a, h⟩ u then 1 else 0) else 0).sum =
      ∑ a : Fin m, if T.Ancestor a u then 1 else 0 := by
    rw [Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro a ha1 ha2
    have ha : a < m := by simp at ha1; exact ha1
    simp [ha]
  rw [hsum_fin, Finset.sum_boole, Nat.cast_id]
  suffices h : ∀ d : ℕ, ∀ x : Fin m, T.depth x = d →
      (Finset.univ.filter fun a : Fin m => T.Ancestor a x).card = d + 1 from
    h (T.depth u) u rfl
  intro d
  induction d with
  | zero =>
    intro x hdx
    have hxr : x = T.root := (T.depth_eq_zero_iff).mp hdx
    subst hxr
    have hfilt : (Finset.univ.filter fun a : Fin m => T.Ancestor a T.root) = {T.root} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ha => (T.depth_eq_zero_iff).mp (by have := T.depth_le_of_ancestor ha; rw [T.depth_root] at this; wr_omega),
        fun h => h ▸ T.ancestor_refl T.root⟩
    rw [hfilt, Finset.card_singleton]
  | succ d ih =>
    intro x hdx
    cases hp : T.parent x with
    | none =>
      have hxr : x = T.root := by
        obtain ⟨k, hk⟩ := T.reaches_root x
        cases k with
        | zero => exact Option.some.inj hk
        | succ k' =>
          rw [Function.iterate_succ_apply] at hk
          change T.step^[k'] (T.parent x) = some T.root at hk
          rw [hp, T.step_iterate_none] at hk; cases hk
      rw [hxr, T.depth_root] at hdx; wr_omega
    | some p =>
      have hdp : T.depth p = d := by have := T.depth_eq_succ_of_parent hp; wr_omega
      have hfilt : (Finset.univ.filter fun a : Fin m => T.Ancestor a x) =
          insert x (Finset.univ.filter fun a : Fin m => T.Ancestor a p) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hax
          by_cases hax_eq : a = x
          · exact Or.inl hax_eq
          · exact Or.inr (T.ancestor_parent_of_ne hax hax_eq hp)
        · rintro (rfl | hap)
          · exact T.ancestor_refl a
          · exact T.ancestor_trans hap (T.ancestor_of_parent hp)
      have hx_not : x ∉ Finset.univ.filter fun a : Fin m => T.Ancestor a p := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hxp; have := T.depth_le_of_ancestor hxp; wr_omega
      rw [hfilt, Finset.card_insert_of_notMem hx_not, ih p hdp]

/-- **Trunk-root maximizer bridge:** `L.trunkRoot` is the unique node `u` that is a common ancestor
of `L.termSet` and has maximum depth (strictly larger than every other common ancestor!). -/
theorem trunkRoot_unique_max_depth {m : ℕ} (L : LabeledTrunkData (Fin m)) (u : Fin m)
    (hca : ∀ t ∈ L.termSet, L.T.Ancestor u t) (hne : u ≠ L.trunkRoot) :
    L.T.depth u < L.T.depth L.trunkRoot := by
  have hanc : L.T.Ancestor u L.trunkRoot := (L.ancestor_trunkRoot_iff u).mpr hca
  have hle := L.T.depth_le_of_ancestor hanc
  by_contra hge
  exact hne (L.T.eq_of_ancestor_of_depth_eq hanc (by wr_omega))

/-- **Alpha-subset equality bridge:** for valid `q` on `B`, `L.α p = L.α u` iff for all `k < W + 1`
with `subIndicator W B X'[k] = 1`, `alpha[p][k] = alpha[u][k]`. -/
theorem alpha_eq_iff_sub_eq {tw W : ℕ} (q : BKState tw W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hX'_ne : X'.Nonempty) (hq : q.IsValid B.card) (p u : Fin q.1.1) :
    (stateTrunkData q hX'_sub hX'_ne hq).α p = (stateTrunkData q hX'_sub hX'_ne hq).α u ↔
      ∀ k < W + 1, (subIndicator W B X').getD k 0 = 1 →
        (encodeBKState tw W q).getD (1 + p.1 * bkNodeWords tw W + 1 + k) 0 =
          (encodeBKState tw W q).getD (1 + u.1 * bkNodeWords tw W + 1 + k) 0 := by
  have hlen := encodeBKState_length tw W q
  have hBlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  have hB_le : B.card ≤ W + 1 := hq.1
  have hget : ∀ (x : Fin q.1.1) (k : ℕ) (hk : k < W + 1),
      (encodeBKState tw W q).getD (1 + x.1 * bkNodeWords tw W + 1 + k) 0 =
        if (⟨k, hk⟩ : Fin (W + 1)) ∈ q.2.alpha x then 1 else 0 := fun x k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := x.1) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
    exact encodeBKState_getElem_alpha tw W q x.2 hk
  constructor
  · intro heq k hkW hsub1
    obtain ⟨hk_len, hvX'⟩ := (subIndicator_eq_one_iff hkW).mp hsub1
    rw [hget p k hkW, hget u k hkW]
    have hmem_iff : (⟨k, hkW⟩ : Fin (W + 1)) ∈ q.2.alpha p ↔ (⟨k, hkW⟩ : Fin (W + 1)) ∈ q.2.alpha u := by
      have hv_iff : (B.sort (· ≤ ·))[k]'hk_len ∈ (stateTrunkData q hX'_sub hX'_ne hq).α p ↔
          (B.sort (· ≤ ·))[k]'hk_len ∈ (stateTrunkData q hX'_sub hX'_ne hq).α u := by rw [heq]
      have hside : ∀ x : Fin q.1.1,
          (B.sort (· ≤ ·))[k]'hk_len ∈ (stateTrunkData q hX'_sub hX'_ne hq).α x ↔
            (⟨k, hkW⟩ : Fin (W + 1)) ∈ q.2.alpha x := fun x => by
        change (B.sort (· ≤ ·))[k]'hk_len ∈ decodeBnd B (q.2.alpha x) ∩ X' ↔ _
        simp only [Finset.mem_inter, hvX', and_true, mem_decodeBnd_iff]
        constructor
        · rintro ⟨j, hj, hj_len, hj_get⟩
          have : j = ⟨k, hkW⟩ := Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp hj_get)
          exact this ▸ hj
        · intro hmem; exact ⟨⟨k, hkW⟩, hmem, hk_len, rfl⟩
      rwa [hside p, hside u] at hv_iff
    by_cases hm : (⟨k, hkW⟩ : Fin (W + 1)) ∈ q.2.alpha p
    · rw [ite_eq_left hm, ite_eq_left (hmem_iff.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (mt hmem_iff.mpr hm)]
  · intro hall
    ext v
    change v ∈ decodeBnd B (q.2.alpha p) ∩ X' ↔ v ∈ decodeBnd B (q.2.alpha u) ∩ X'
    simp only [Finset.mem_inter]
    constructor <;> rintro ⟨hdec, hvX'⟩ <;> refine ⟨?_, hvX'⟩
    · obtain ⟨j, hj, hj_len, rfl⟩ := mem_decodeBnd_iff.mp hdec
      have heq := hall j.1 j.2 ((subIndicator_eq_one_iff j.2).mpr ⟨hj_len, hvX'⟩)
      rw [hget p j.1 j.2, hget u j.1 j.2, ite_eq_left hj] at heq
      have hju : j ∈ q.2.alpha u := by by_contra hno; rw [ite_eq_right hno] at heq; wr_omega
      exact mem_decodeBnd_iff.mpr ⟨j, hju, hj_len, rfl⟩
    · obtain ⟨j, hj, hj_len, rfl⟩ := mem_decodeBnd_iff.mp hdec
      have heq := hall j.1 j.2 ((subIndicator_eq_one_iff j.2).mpr ⟨hj_len, hvX'⟩)
      rw [hget p j.1 j.2, hget u j.1 j.2, ite_eq_left hj] at heq
      have hjp : j ∈ q.2.alpha p := by by_contra hno; rw [ite_eq_right hno] at heq; wr_omega
      exact mem_decodeBnd_iff.mpr ⟨j, hjp, hj_len, rfl⟩

/-- **AncMat lookup bridge:** when `anc = (ancMatLoop (encodeBKState tw W q) ...).2` for valid `q`
with `B.card ≠ 0`, `anc.getD (a * m + u) 0 = if T.Ancestor a u then 1 else 0`. -/
theorem ancMatLoop_encodeBKState_getD {tw W : ℕ} (q : BKState tw W)
    (hm_pos : 0 < q.1.1) (hroot : IsRootedParent hm_pos q.2.parent) (a u : Fin q.1.1) :
    let buf := encodeBKState tw W q
    let m := q.1.1
    let anc := (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2
    anc.getD (a.1 * m + u.1) 0 =
      if (rootedTreeOfParent hm_pos q.2.parent hroot).Ancestor a u then 1 else 0 := by
  intro buf m anc
  have hlen := encodeBKState_length tw W q
  have h0 : buf.getD 0 0 = m := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q
  have hpb : BufParBounds buf (bkNodeWords tw W) m := by
    refine ⟨hm_pos, ?_, fun i hi1 him => ?_⟩
    · have h00 := encodeBKState_getElem_par tw W q hm_pos
      simp only [Nat.zero_mul, Nat.add_zero] at h00
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := 0) (by have := q.1.2; wr_omega); unfold bkNodeWords at this; wr_omega),
        h00, hroot.1]
    · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
        encodeBKState_getElem_par tw W q him]
      cases hp : q.2.parent ⟨i, him⟩ with
      | none =>
        exfalso
        have := hroot.eq_zero_of_parent_none ⟨i, him⟩ hp
        have h0i : i = 0 := congrArg Fin.val this; wr_omega
      | some p => simp only; have := p.2; wr_omega
  have hpar_eq : bufParFn buf (bkNodeWords tw W) m hpb = q.2.parent := by
    funext ⟨i, hi⟩
    dsimp only [bufParFn]
    have hg : buf.getD (1 + i * bkNodeWords tw W) 0 =
        match q.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_par tw W q hi
    cases hp : q.2.parent ⟨i, hi⟩ with
    | none =>
      rw [hp] at hg; change buf.getD (1 + i * bkNodeWords tw W) 0 = 0 at hg
      rw [dite_eq_left hg]
    | some p =>
      rw [hp] at hg; change buf.getD (1 + i * bkNodeWords tw W) 0 = p.1 + 1 at hg
      rw [dite_eq_right (by rw [hg]; wr_omega)]
      congr 1; apply Fin.ext; dsimp only; rw [hg]; wr_omega
  have hspec := ancMatLoop_spec hpb m le_rfl
  have htrue : (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).1 = true := by
    refine hspec.1.mpr fun x _ => ?_
    rw [hpar_eq]
    exact ((isRootedParent_walk_iff hm_pos q.2.parent).mp hroot).2 x
  have hget := hspec.2 htrue a u
  rw [hpar_eq] at hget
  change (ancMatLoop buf (bkNodeWords tw W) m m (List.replicate (m * m) 0)).2.getD (a.1 * m + u.1) 0 = _
  rw [hget]
  have hu : u.1 < m := u.2
  simp only [hu, true_and]
  have hiff := ancestor_walk_iff hm_pos q.2.parent hroot a u
  by_cases ha : (rootedTreeOfParent hm_pos q.2.parent hroot).Ancestor a u
  · rw [ite_eq_left (hiff.mp ha), ite_eq_left ha]
  · rw [ite_eq_right (mt hiff.mpr ha), ite_eq_right ha]

end BKProjectMath

/-! ## Section 2: Verified Trunk-Marking Procedures -/

section WramBKProjMark

/-- Sums the length-`(W + 1)` indicator array `sub` (`= X'.card`). -/
wram_def bkProjSubCard (psub, W) {
  s := 0
  for k in 0 .. W + 1 {
    s := s + mem[psub + k]
  }
  return s
}

def bkProjSubCardSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (sub, W) args =>
    ⨆ psub : ℕ,
      ⌜args = [psub, W] ∧ sub.length = W + 1 ∧ sub.sum < 2 ^ ws ∧ W + 4 < 2 ^ ws⌝ *
        Assn.list psub sub
  post := fun (sub, W) args r =>
    ⨆ psub : ℕ,
      ⌜args = [psub, W] ∧ r = sub.sum⌝ * Assn.list psub sub

theorem bkProjSubCard_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjSubCard) :
    Meets ws prog f ((bkProjSubCardSpec ws).withCost fun (_, W) _ => 30 * (W + 1) + 30) := by
  sep_enter ⟨sub, W⟩ with hlen hsum hws
  sep_words
  sep_step
  sep_for (fun k =>
    ⟨[psub, W, (sub.take k).sum, k],
     k ≤ W + 1,
     18 * (W + 1 - k) + 4,
     [Assn.list psub sub]⟩)
  · have hnext : (sub.take (k + 1)).sum = (sub.take k).sum + sub[k]'(by wr_omega) := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.sum_append, List.sum_singleton]
    have hle : (sub.take (k + 1)).sum ≤ sub.sum := by
      have hsp := List.take_append_drop (k + 1) sub
      have : (sub.take (k + 1)).sum + (sub.drop (k + 1)).sum = sub.sum := by
        rw [← List.sum_append, hsp]
      wr_omega
    have hw : (sub.take k).sum + sub[k]'(by wr_omega) < 2 ^ ws := by wr_omega
    sep_run
  · have htake : sub.take (W + 1) = sub := List.take_of_length_le (by wr_omega)
    sep_run

/-- Checks `BufProjIsTerm buf sub tw W u`: `∃ k < W + 1, sub[k] = 1 ∧ BufIsTop buf tw W k u`. -/
def BufProjIsTerm (buf sub : List ℕ) (tw W u : ℕ) : Prop :=
  ∃ k < W + 1, sub.getD k 0 = 1 ∧ BufIsTop buf tw W k u

wram_def bkProjIsTerm (pq, tw, W, psub, u) {
  stride := W + 2 * tw + 6
  p := mem[pq + 1 + u * stride]
  for k in 0 .. W + 1 {
    if mem[psub + k] == 1 {
      a := mem[pq + 1 + u * stride + 1 + k]
      if a == 1 {
        if p == 0 {
          return 1
        } else {
          pa := mem[pq + 1 + (p - 1) * stride + 1 + k]
          if pa == 0 {
            return 1
          }
        }
      }
    }
  }
  return 0
}

noncomputable def bkProjIsTermSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, tw, W, u) args =>
    ⨆ (pq : ℕ) (psub : ℕ),
      ⌜args = [pq, tw, W, psub, u] ∧ buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0) ∧
        u < buf.getD 0 0 ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub
  post := fun (buf, sub, tw, W, u) args r =>
    ⨆ (pq : ℕ) (psub : ℕ),
      ⌜args = [pq, tw, W, psub, u] ∧ r = if BufProjIsTerm buf sub tw W u then 1 else 0⌝ *
        Assn.list pq buf * Assn.list psub sub

theorem bkProjIsTerm_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjIsTerm) :
    Meets ws prog f ((bkProjIsTermSpec ws).withCost fun (_, _, _, W, _) _ => 80 * (W + 1) + 55) := by
  sep_enter ⟨buf, sub, tw, W, u⟩ with hlen hsub_len hmM hpb hu hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + u * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
  have hp_idx : 1 + u * (W + 2 * tw + 6) < buf.length := by unfold bkNodeWords at hend; wr_omega
  sep_step; subst hstride
  sep_step
  have hp_getD : p = buf.getD (1 + u * bkNodeWords tw W) 0 := by
    rw [hp_1, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
  sep_for (fun k (t : ℕ × ℕ) =>
    ⟨[pq, tw, W, psub, u, W + 2 * tw + 6, p, k, t.1, t.2],
     k ≤ W + 1 ∧ ∀ j < k, ¬ (sub.getD j 0 = 1 ∧ BufIsTop buf tw W j u),
     64 * (W + 1 - k) + 8,
     [Assn.list pq buf, Assn.list psub sub]⟩) with ⟨a0, pa0⟩
  · have ha_idx : 1 + u * (W + 2 * tw + 6) + 1 + k < buf.length := by unfold bkNodeWords at hend; wr_omega
    have hsub_getD : sub[k]'(by wr_omega) = sub.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step
    · -- `sub[k] = 1`
      sep_step
      have ha_getD : a = buf.getD (1 + u * bkNodeWords tw W + 1 + k) 0 := by
        rw [ha, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
      sep_step
      · -- `a = 1`
        sep_step
        · -- `p = 0`
          have htop : BufIsTop buf tw W k u := ⟨by rw [← ha_getD]; exact hcond_1, Or.inl (by rw [← hp_getD]; exact hcond_2)⟩
          have hok : BufProjIsTerm buf sub tw W u := ⟨k, hhi, by rw [← hsub_getD]; exact hcond, htop⟩
          sep_run
        · -- `p ≠ 0`
          have hp_le : p ≤ buf.getD 0 0 := by
            rw [hp_getD]
            by_cases hu0 : u = 0
            · exfalso; rw [hu0, Nat.zero_mul, Nat.add_zero] at hp_getD; rw [hpb.2.1] at hp_getD; exact hcond_2 hp_getD
            · exact (hpb.2.2 u (by wr_omega) hu).2
          have hendP : 1 + (p - 1) * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
            rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
          have hpa_idx : 1 + (p - 1) * (W + 2 * tw + 6) + 1 + k < buf.length := by
            unfold bkNodeWords at hendP; wr_omega
          sep_step
          have hpa_getD : pa =
              buf.getD (1 + (buf.getD (1 + u * bkNodeWords tw W) 0 - 1) * bkNodeWords tw W + 1 + k) 0 := by
            rw [hpa, ← hp_getD, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
          sep_step
          · have htop : BufIsTop buf tw W k u := ⟨by rw [← ha_getD]; exact hcond_1,
              Or.inr (by rw [← hpa_getD]; exact hcond_3)⟩
            have hok : BufProjIsTerm buf sub tw W u := ⟨k, hhi, by rw [← hsub_getD]; exact hcond, htop⟩
            sep_run
          · have hnot_k : ¬ (sub.getD k 0 = 1 ∧ BufIsTop buf tw W k u) := by
              rintro ⟨_, _, hp0 | hpa0⟩
              · rw [← hp_getD] at hp0; exact hcond_2 hp0
              · rw [← hpa_getD] at hpa0; exact hcond_3 hpa0
            sep_run
            intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact hinv_1 j hlt
            · exact hnot_k
      · -- `a ≠ 1`
        have hnot_k : ¬ (sub.getD k 0 = 1 ∧ BufIsTop buf tw W k u) := fun h => by
          have h1 := h.2.1; rw [← ha_getD] at h1; exact hcond_1 h1
        sep_run
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_1 j hlt
        · exact hnot_k
    · -- `sub[k] ≠ 1`
      have hnot_k : ¬ (sub.getD k 0 = 1 ∧ BufIsTop buf tw W k u) := fun h => by
        rw [← hsub_getD] at h; exact hcond h.1
      sep_run
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hinv_1 j hlt
      · exact hnot_k
  · have hnot : ¬ BufProjIsTerm buf sub tw W u := by rintro ⟨k, hk, h1, h2⟩; exact hinv_1 k hk ⟨h1, h2⟩
    sep_run

/-- Marks `pterm[0..m-1]` with `termList buf sub tw W m`. -/
noncomputable def projTermList (buf sub : List ℕ) (tw W m : ℕ) : List ℕ :=
  (List.range m).map fun u => if BufProjIsTerm buf sub tw W u then 1 else 0

lemma projTermList_length (buf sub : List ℕ) (tw W m : ℕ) :
    (projTermList buf sub tw W m).length = m := by simp [projTermList]

wram_def bkProjMarkTerms (isTermP : ℕ) (pq, tw, W, psub, pterm) {
  m := mem[pq]
  for u in 0 .. m {
    v := isTermP(pq, tw, W, psub, u)
    mem[pterm + u] := v
    skip
  }
  return 0
}

noncomputable def bkProjMarkTermsSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, tw, W) args =>
    ⨆ (pq : ℕ) (psub : ℕ) (pterm : ℕ),
      ⌜args = [pq, tw, W, psub, pterm] ∧ buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0) ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.block pterm (buf.getD 0 0)
  post := fun (buf, sub, tw, W) args r =>
    ⨆ (pq : ℕ) (psub : ℕ) (pterm : ℕ),
      ⌜args = [pq, tw, W, psub, pterm] ∧ r = 0⌝ *
        Assn.list pq buf * Assn.list psub sub *
        Assn.list pterm (projTermList buf sub tw W (buf.getD 0 0))

theorem bkProjMarkTerms_meets {ws : ℕ} {prog : Program} {f isTermP : ℕ} {Tit : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjMarkTerms isTermP))
    (hit : Meets ws prog isTermP ((bkProjIsTermSpec ws).withCost fun x _ => Tit x.2.2.2.1)) :
    Meets ws prog f ((bkProjMarkTermsSpec ws).withCost fun (buf, _, _, W) _ =>
      buf.getD 0 0 * (Tit W + 30) + 35) := by
  sep_enter ⟨buf, sub, tw, W⟩ with hlen hsub_len hmM hpb hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  sep_step
  sep_for (fun u (v0 : ℕ) =>
    ⟨[pq, tw, W, psub, pterm, buf[0]'hlen_pos, u, v0],
     u ≤ buf.getD 0 0,
     (buf.getD 0 0 - u) * (Tit W + 18) + 4,
     [Assn.list pq buf, Assn.list psub sub,
      Assn.list pterm (projTermList buf sub tw W u),
      Assn.block (pterm + u) (buf.getD 0 0 - u)]⟩) with v0
  · have hhi' : u < buf.getD 0 0 := hget0 ▸ hhi
    have hmul_c : (buf.getD 0 0 - u) * (Tit W + 18) =
        (Tit W + 18) + (buf.getD 0 0 - (u + 1)) * (Tit W + 18) := by
      conv_lhs => rw [show buf.getD 0 0 - u = 1 + (buf.getD 0 0 - (u + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    sep_apply (show Assn.block (pterm + u) (buf.getD 0 0 - u) =
      ⨆ x : ℕ, ((pterm + u) ↦ x) * Assn.block (pterm + u + 1) (buf.getD 0 0 - (u + 1)) from by
        rw [show buf.getD 0 0 - u = (buf.getD 0 0 - (u + 1)) + 1 by wr_omega, Assn.block_succ])
    sep_step
    sep_step
    have happ : Assn.list pterm (projTermList buf sub tw W u) * ((pterm + u) ↦ v) =
        Assn.list pterm (projTermList buf sub tw W (u + 1)) := by
      rw [show pterm + u = pterm + (projTermList buf sub tw W u).length by rw [projTermList_length],
        ← Assn.list_singleton, ← Assn.list_append]
      congr 1
      simp [projTermList, List.range_succ, hv]
    sep_apply happ
    sep_run
  · have h0b : buf.getD 0 0 - buf[0]'hlen_pos = 0 := by wr_omega
    rw [h0b, Assn.block_zero, hget0]
    sep_run
  · simp only [projTermList, List.range_zero, List.map_nil, Assn.list_nil, Nat.sub_zero, one_mul, hget0]
    refine Assn.credits_le_gc ?_
    push_cast
    have hrew : (buf.getD 0 0 : ℤ) * ((Tit W : ℤ) + 30) - (buf.getD 0 0 : ℤ) * ((Tit W : ℤ) + 18) =
        12 * (buf.getD 0 0 : ℤ) := by ring
    wr_linarith

/-- Checks if `u` is a common ancestor of all nodes `t` with `term[t] = 1`. -/
def BufIsCommonAnc (anc term : List ℕ) (m u : ℕ) : Prop :=
  ∀ t < m, term.getD t 0 = 1 → anc.getD (u * m + t) 0 = 1

wram_def bkProjIsCommonAnc (m, panc, pterm, u) {
  base := u * m
  for t in 0 .. m {
    if mem[pterm + t] == 1 {
      if mem[panc + base + t] == 0 {
        return 0
      }
    }
  }
  return 1
}

def bkProjIsCommonAncSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (anc, term, m, u) args =>
    ⨆ (panc : ℕ) (pterm : ℕ),
      ⌜args = [m, panc, pterm, u] ∧ anc.length = m * m ∧ term.length = m ∧ u < m ∧
        (∀ x ∈ anc, x ≤ 1) ∧ m * m + 16 < 2 ^ ws⌝ *
        Assn.list panc anc * Assn.list pterm term
  post := fun (anc, term, m, u) args r =>
    ⨆ (panc : ℕ) (pterm : ℕ),
      ⌜args = [m, panc, pterm, u] ∧ r = if BufIsCommonAnc anc term m u then 1 else 0⌝ *
        Assn.list panc anc * Assn.list pterm term

theorem bkProjIsCommonAnc_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjIsCommonAnc) :
    Meets ws prog f ((bkProjIsCommonAncSpec ws).withCost fun (_, _, m, _) _ => 45 * m + 35) := by
  sep_enter ⟨anc, term, m, u⟩ with hanc_len hterm_len hu hanc01 hws
  sep_words
  have hum_le : (u + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by wr_omega)
  have hum_lt : u * m < 2 ^ ws := by rw [Nat.add_mul, Nat.one_mul] at hum_le; wr_omega
  sep_step
  sep_for (fun t =>
    ⟨[m, panc, pterm, u, u * m, t],
     t ≤ m ∧ ∀ j < t, term.getD j 0 = 1 → anc.getD (u * m + j) 0 = 1,
     30 * (m - t) + 4,
     [Assn.list panc anc, Assn.list pterm term]⟩)
  · have hidx : u * m + t < anc.length := by rw [hanc_len]; rw [Nat.add_mul, Nat.one_mul] at hum_le; wr_omega
    have ht_getD : term[t]'(by wr_omega) = term.getD t 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have ha_getD : anc[u * m + t]'hidx = anc.getD (u * m + t) 0 := (List.getD_eq_getElem _ _ hidx).symm
    have ha01 : anc[u * m + t]'hidx ≤ 1 := hanc01 _ (List.getElem_mem hidx)
    sep_step
    · sep_step
      · have hnot : ¬ BufIsCommonAnc anc term m u := fun h => by
          have := h t hhi (by rw [← ht_getD]; exact hcond); rw [← ha_getD] at this; wr_omega
        sep_run
      · sep_run
        intro j hj htj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_1 j hlt htj
        · rw [← ha_getD]; wr_omega
    · sep_run
      intro j hj htj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hinv_1 j hlt htj
      · rw [← ht_getD] at htj; exact absurd htj hcond
  · have hok : BufIsCommonAnc anc term m u := hinv_1
    sep_run

/-- Counts the number of ancestors `a < m` of `u` in the `m × m` matrix `anc`. -/
def bufAncCount (anc : List ℕ) (m u k : ℕ) : ℕ :=
  ((List.range k).map fun a => anc.getD (a * m + u) 0).sum

lemma bufAncCount_succ (anc : List ℕ) (m u k : ℕ) :
    bufAncCount anc m u (k + 1) = bufAncCount anc m u k + anc.getD (k * m + u) 0 := by
  simp [bufAncCount, List.range_succ]

lemma bufAncCount_le {anc : List ℕ} {m u : ℕ} (h01 : ∀ x ∈ anc, x ≤ 1) :
    ∀ k, bufAncCount anc m u k ≤ k := by
  intro k
  induction k with
  | zero => simp [bufAncCount]
  | succ k' ih =>
    rw [bufAncCount_succ]
    have h1 : anc.getD (k' * m + u) 0 ≤ 1 := by
      by_cases h : k' * m + u < anc.length
      · rw [List.getD_eq_getElem _ _ h]; exact h01 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by wr_omega)]; wr_omega
    wr_omega

wram_def bkProjAncCount (m, panc, u) {
  c := 0
  for a in 0 .. m {
    c := c + mem[panc + a * m + u]
  }
  return c
}

def bkProjAncCountSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (anc, m, u) args =>
    ⨆ panc : ℕ,
      ⌜args = [m, panc, u] ∧ anc.length = m * m ∧ u < m ∧ (∀ x ∈ anc, x ≤ 1) ∧
        m * m + 16 < 2 ^ ws⌝ *
        Assn.list panc anc
  post := fun (anc, m, u) args r =>
    ⨆ panc : ℕ,
      ⌜args = [m, panc, u] ∧ r = bufAncCount anc m u m⌝ * Assn.list panc anc

theorem bkProjAncCount_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjAncCount) :
    Meets ws prog f ((bkProjAncCountSpec ws).withCost fun (_, m, _) _ => 32 * m + 30) := by
  sep_enter ⟨anc, m, u⟩ with hlen hu h01 hws
  sep_words
  sep_step
  sep_for (fun a =>
    ⟨[m, panc, u, bufAncCount anc m u a, a],
     a ≤ m,
     20 * (m - a) + 4,
     [Assn.list panc anc]⟩)
  · have ham_le : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by wr_omega)
    have hidx : a * m + u < anc.length := by rw [hlen]; rw [Nat.add_mul, Nat.one_mul] at ham_le; wr_omega
    have hgetD : anc[a * m + u]'hidx = anc.getD (a * m + u) 0 := (List.getD_eq_getElem _ _ hidx).symm
    have hle := bufAncCount_le h01 (m := m) (u := u) a
    have ha01 := h01 _ (List.getElem_mem hidx)
    have hsum_w : bufAncCount anc m u a + anc[a * m + u]'hidx < 2 ^ ws := by
      have hm_le : m ≤ m * m := Nat.le_mul_of_pos_left m (by wr_omega)
      wr_omega
    have hsucc := bufAncCount_succ anc m u a
    sep_run
  · sep_run

/-- Pure model of the trunk-root selection loop (`bkProjTrunkRoot`): tracks `(bestU, bestC)` over
nodes `0 .. k - 1`, updating whenever `u` is a common ancestor with strictly greater `ancCount`. -/
noncomputable def projRootLoop (anc term : List ℕ) (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := projRootLoop anc term m k
    if BufIsCommonAnc anc term m k ∧ prev.2 < bufAncCount anc m k m then
      (k, bufAncCount anc m k m)
    else prev

/-- If `r < m` is a common ancestor of `term` with `bufAncCount anc m r m > 0` and strictly larger
`bufAncCount` than every other common ancestor `u ≠ r`, then `(projRootLoop anc term m m).1 = r`. -/
theorem projRootLoop_eq_unique_max {anc term : List ℕ} {m r : ℕ} (hr : r < m)
    (hca_r : BufIsCommonAnc anc term m r) (hpos_r : 0 < bufAncCount anc m r m)
    (hmax : ∀ u < m, BufIsCommonAnc anc term m u → u ≠ r →
      bufAncCount anc m u m < bufAncCount anc m r m) :
    (projRootLoop anc term m m).1 = r := by
  have hinv : ∀ k ≤ m,
      (k ≤ r → (projRootLoop anc term m k).2 < bufAncCount anc m r m) ∧
      (r < k → projRootLoop anc term m k = (r, bufAncCount anc m r m)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => hpos_r, fun h => by wr_omega⟩
    | succ k' ih =>
      obtain ⟨hlo, hhi⟩ := ih (by wr_omega)
      simp only [projRootLoop]
      by_cases hkr : k' < r
      · refine ⟨fun _ => ?_, fun h => by wr_omega⟩
        split_ifs with hc
        · exact hmax k' (by wr_omega) hc.1 (by wr_omega)
        · exact hlo (by wr_omega)
      · by_cases hkeq : k' = r
        · subst hkeq
          refine ⟨fun h => by wr_omega, fun _ => ?_⟩
          have hlt := hlo le_rfl
          rw [ite_eq_left ⟨hca_r, hlt⟩]
        · refine ⟨fun h => by wr_omega, fun _ => ?_⟩
          have hprev := hhi (by wr_omega)
          rw [hprev]
          have hnot : ¬ (BufIsCommonAnc anc term m k' ∧ bufAncCount anc m r m < bufAncCount anc m k' m) := by
            rintro ⟨hca, hgt⟩; have := hmax k' (by wr_omega) hca (by wr_omega); wr_omega
          rw [ite_eq_right hnot]
  exact congrArg Prod.fst ((hinv m le_rfl).2 hr)

wram_def bkProjTrunkRoot (isCAncP ancCntP : ℕ) (m, panc, pterm) {
  bestU := 0
  bestC := 0
  for u in 0 .. m {
    ok := isCAncP(m, panc, pterm, u)
    if ok == 1 {
      c := ancCntP(m, panc, u)
      if bestC < c {
        bestU := u
        bestC := c
      }
    }
  }
  return bestU
}

noncomputable def bkProjTrunkRootSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (anc, term, m) args =>
    ⨆ (panc : ℕ) (pterm : ℕ),
      ⌜args = [m, panc, pterm] ∧ anc.length = m * m ∧ term.length = m ∧ 0 < m ∧
        (∀ x ∈ anc, x ≤ 1) ∧ m * m + 16 < 2 ^ ws⌝ *
        Assn.list panc anc * Assn.list pterm term
  post := fun (anc, term, m) args r =>
    ⨆ (panc : ℕ) (pterm : ℕ),
      ⌜args = [m, panc, pterm] ∧ r = (projRootLoop anc term m m).1⌝ *
        Assn.list panc anc * Assn.list pterm term

theorem bkProjTrunkRoot_meets {ws : ℕ} {prog : Program} {f isCAncP ancCntP : ℕ}
    {Tca Tcnt : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjTrunkRoot isCAncP ancCntP))
    (hca : Meets ws prog isCAncP ((bkProjIsCommonAncSpec ws).withCost fun x _ => Tca x.2.2.1))
    (hcnt : Meets ws prog ancCntP ((bkProjAncCountSpec ws).withCost fun x _ => Tcnt x.2.1)) :
    Meets ws prog f ((bkProjTrunkRootSpec ws).withCost fun (_, _, m) _ =>
      m * (Tca m + Tcnt m + 42) + 40) := by
  sep_enter ⟨anc, term, m⟩ with hanc_len hterm_len hm_pos h01 hws
  sep_words
  sep_step; sep_step
  sep_for (fun u (t : ℕ × ℕ) =>
    ⟨[m, panc, pterm, (projRootLoop anc term m u).1, (projRootLoop anc term m u).2, u, t.1, t.2],
     u ≤ m,
     (m - u) * (Tca m + Tcnt m + 30) + 4,
     [Assn.list panc anc, Assn.list pterm term]⟩) with ⟨ok0, c0⟩
  · have hmul_c : (m - u) * (Tca m + Tcnt m + 30) =
        (Tca m + Tcnt m + 30) + (m - (u + 1)) * (Tca m + Tcnt m + 30) := by
      conv_lhs => rw [show m - u = 1 + (m - (u + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    sep_step
    sep_step
    · rw [hok] at hcond
      have hca_u : BufIsCommonAnc anc term m u := by
        by_contra hno; rw [ite_eq_right hno] at hcond; cases hcond
      sep_step
      sep_step
      · have hnext : projRootLoop anc term m (u + 1) = (u, bufAncCount anc m u m) := by
          simp only [projRootLoop]; rw [ite_eq_left ⟨hca_u, hcond_1⟩]
        sep_run
      · have hnext : projRootLoop anc term m (u + 1) = projRootLoop anc term m u := by
          simp only [projRootLoop]; rw [ite_eq_right (fun h => by wr_omega)]
        sep_run
    · rw [hok] at hcond
      have hnca_u : ¬ BufIsCommonAnc anc term m u := fun h => by simp [h] at hcond
      have hnext : projRootLoop anc term m (u + 1) = projRootLoop anc term m u := by
        simp only [projRootLoop]; rw [ite_eq_right (fun h => hnca_u h.1)]
      sep_run
  · sep_run

/-- Checks `BufIsTrunk anc term m r u`: `anc[r * m + u] = 1 ∧ ∃ t < m, term[t] = 1 ∧ anc[u * m + t] = 1`. -/
def BufIsTrunk (anc term : List ℕ) (m r u : ℕ) : Prop :=
  anc.getD (r * m + u) 0 = 1 ∧ ∃ t < m, term.getD t 0 = 1 ∧ anc.getD (u * m + t) 0 = 1

wram_def bkProjIsTrunk (m, panc, pterm, r, u) {
  if mem[panc + r * m + u] == 0 {
    return 0
  }
  base := u * m
  for t in 0 .. m {
    if mem[pterm + t] == 1 {
      if mem[panc + base + t] == 1 {
        return 1
      }
    }
  }
  return 0
}

def bkProjIsTrunkSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (anc, term, m, r, u) args =>
    ⨆ (panc : ℕ) (pterm : ℕ),
      ⌜args = [m, panc, pterm, r, u] ∧ anc.length = m * m ∧ term.length = m ∧ r < m ∧ u < m ∧
        (∀ x ∈ anc, x ≤ 1) ∧ m * m + 16 < 2 ^ ws⌝ *
        Assn.list panc anc * Assn.list pterm term
  post := fun (anc, term, m, r, u) args res =>
    ⨆ (panc : ℕ) (pterm : ℕ),
      ⌜args = [m, panc, pterm, r, u] ∧ res = if BufIsTrunk anc term m r u then 1 else 0⌝ *
        Assn.list panc anc * Assn.list pterm term

theorem bkProjIsTrunk_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjIsTrunk) :
    Meets ws prog f ((bkProjIsTrunkSpec ws).withCost fun (_, _, m, _, _) _ => 45 * m + 45) := by
  sep_enter ⟨anc, term, m, r, u⟩ with hanc_len hterm_len hr hu hanc01 hws
  sep_words
  have hrm_le : (r + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by wr_omega)
  have hum_le : (u + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by wr_omega)
  have hru_idx : r * m + u < anc.length := by rw [hanc_len]; rw [Nat.add_mul, Nat.one_mul] at hrm_le; wr_omega
  have hru_getD : anc[r * m + u]'hru_idx = anc.getD (r * m + u) 0 := (List.getD_eq_getElem _ _ hru_idx).symm
  have hru01 : anc[r * m + u]'hru_idx ≤ 1 := hanc01 _ (List.getElem_mem hru_idx)
  sep_step
  · have hnot : ¬ BufIsTrunk anc term m r u := fun h => by have h1 := h.1; rw [← hru_getD] at h1; wr_omega
    sep_run
  · have hru1 : anc.getD (r * m + u) 0 = 1 := by rw [← hru_getD]; wr_omega
    have hum_lt : u * m < 2 ^ ws := by rw [Nat.add_mul, Nat.one_mul] at hum_le; wr_omega
    sep_step -- skip
    sep_step
    sep_for (fun t =>
      ⟨[m, panc, pterm, r, u, u * m, t],
       t ≤ m ∧ ∀ j < t, ¬ (term.getD j 0 = 1 ∧ anc.getD (u * m + j) 0 = 1),
       30 * (m - t) + 4,
       [Assn.list panc anc, Assn.list pterm term]⟩)
    · have hidx : u * m + t < anc.length := by rw [hanc_len]; rw [Nat.add_mul, Nat.one_mul] at hum_le; wr_omega
      have ht_getD : term[t]'(by wr_omega) = term.getD t 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have ha_getD : anc[u * m + t]'hidx = anc.getD (u * m + t) 0 := (List.getD_eq_getElem _ _ hidx).symm
      sep_step
      · sep_step
        · have hok : BufIsTrunk anc term m r u := ⟨hru1, t, hhi, by rw [← ht_getD]; exact hcond_1,
            by rw [← ha_getD]; exact hcond_2⟩
          sep_run
        · sep_run
          intro j hj hcontra
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hinv_1 j hlt hcontra
          · rw [← ha_getD] at hcontra; exact hcond_2 hcontra.2
      · sep_run
        intro j hj hcontra
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_1 j hlt hcontra
        · rw [← ht_getD] at hcontra; exact hcond_1 hcontra.1
    · have hnot : ¬ BufIsTrunk anc term m r u := by rintro ⟨_, t, ht, h1, h2⟩; exact hinv_1 t ht ⟨h1, h2⟩
      sep_run

/-- Marks `ptrunk[0..m-1]` with `projTrunkList anc term m r m`. -/
noncomputable def projTrunkList (anc term : List ℕ) (m r k : ℕ) : List ℕ :=
  (List.range k).map fun u => if BufIsTrunk anc term m r u then 1 else 0

lemma projTrunkList_length (anc term : List ℕ) (m r k : ℕ) :
    (projTrunkList anc term m r k).length = k := by simp [projTrunkList]

wram_def bkProjMarkTrunk (isTrunkP : ℕ) (m, panc, pterm, r, ptrunk) {
  for u in 0 .. m {
    v := isTrunkP(m, panc, pterm, r, u)
    mem[ptrunk + u] := v
    skip
  }
  return 0
}

def bkProjMarkTrunkSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (anc, term, m, r) args =>
    ⨆ (panc : ℕ) (pterm : ℕ) (ptrunk : ℕ),
      ⌜args = [m, panc, pterm, r, ptrunk] ∧ anc.length = m * m ∧ term.length = m ∧ r < m ∧
        (∀ x ∈ anc, x ≤ 1) ∧ m * m + 16 < 2 ^ ws⌝ *
        Assn.list panc anc * Assn.list pterm term * Assn.block ptrunk m
  post := fun (anc, term, m, r) args res =>
    ⨆ (panc : ℕ) (pterm : ℕ) (ptrunk : ℕ),
      ⌜args = [m, panc, pterm, r, ptrunk] ∧ res = 0⌝ *
        Assn.list panc anc * Assn.list pterm term * Assn.list ptrunk (projTrunkList anc term m r m)

theorem bkProjMarkTrunk_meets {ws : ℕ} {prog : Program} {f isTrunkP : ℕ} {Tit : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjMarkTrunk isTrunkP))
    (hit : Meets ws prog isTrunkP ((bkProjIsTrunkSpec ws).withCost fun x _ => Tit x.2.2.1)) :
    Meets ws prog f ((bkProjMarkTrunkSpec ws).withCost fun (_, _, m, _) _ => m * (Tit m + 30) + 30) := by
  sep_enter ⟨anc, term, m, r⟩ with hanc_len hterm_len hr h01 hws
  sep_words
  sep_for (fun u (v0 : ℕ) =>
    ⟨[m, panc, pterm, r, ptrunk, u, v0],
     u ≤ m,
     (m - u) * (Tit m + 18) + 4,
     [Assn.list panc anc, Assn.list pterm term,
      Assn.list ptrunk (projTrunkList anc term m r u),
      Assn.block (ptrunk + u) (m - u)]⟩) with v0
  · have hmul_c : (m - u) * (Tit m + 18) = (Tit m + 18) + (m - (u + 1)) * (Tit m + 18) := by
      conv_lhs => rw [show m - u = 1 + (m - (u + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    sep_apply (show Assn.block (ptrunk + u) (m - u) =
      ⨆ x : ℕ, ((ptrunk + u) ↦ x) * Assn.block (ptrunk + u + 1) (m - (u + 1)) from by
        rw [show m - u = (m - (u + 1)) + 1 by wr_omega, Assn.block_succ])
    sep_step
    sep_step
    have happ : Assn.list ptrunk (projTrunkList anc term m r u) * ((ptrunk + u) ↦ v) =
        Assn.list ptrunk (projTrunkList anc term m r (u + 1)) := by
      rw [show ptrunk + u = ptrunk + (projTrunkList anc term m r u).length by rw [projTrunkList_length],
        ← Assn.list_singleton, ← Assn.list_append]
      congr 1; simp [projTrunkList, List.range_succ, hv]
    sep_apply happ
    sep_run
  · simp only [Nat.sub_self, Assn.block_zero]
    sep_run
  · simp only [projTrunkList, List.range_zero, List.map_nil, Assn.list_nil, Nat.sub_zero, one_mul]
    refine Assn.credits_le_gc ?_
    push_cast
    have hrew : (m : ℤ) * ((Tit m : ℤ) + 30) - (m : ℤ) * ((Tit m : ℤ) + 18) = 12 * (m : ℤ) := by ring
    wr_linarith

/-- Counts trunk children of `u`: `{c < k | trunk[c] = 1 ∧ par[c] = u + 1}`. -/
def bufTrunkDeg (buf trunk : List ℕ) (tw W u k : ℕ) : ℕ :=
  ((List.range k).map fun c =>
    if trunk.getD c 0 = 1 ∧ buf.getD (1 + c * bkNodeWords tw W) 0 = u + 1 then 1 else 0).sum

lemma bufTrunkDeg_succ (buf trunk : List ℕ) (tw W u k : ℕ) :
    bufTrunkDeg buf trunk tw W u (k + 1) = bufTrunkDeg buf trunk tw W u k +
      if trunk.getD k 0 = 1 ∧ buf.getD (1 + k * bkNodeWords tw W) 0 = u + 1 then 1 else 0 := by
  simp [bufTrunkDeg, List.range_succ]

lemma bufTrunkDeg_le (buf trunk : List ℕ) (tw W u k : ℕ) : bufTrunkDeg buf trunk tw W u k ≤ k := by
  induction k with
  | zero => simp [bufTrunkDeg]
  | succ k' ih => rw [bufTrunkDeg_succ]; split_ifs <;> wr_omega

wram_def bkProjTrunkDeg (pq, tw, W, ptrunk, u) {
  m := mem[pq]
  stride := W + 2 * tw + 6
  deg := 0
  for c in 0 .. m {
    if mem[ptrunk + c] == 1 {
      if mem[pq + 1 + c * stride] == u + 1 {
        deg := deg + 1
      }
    }
  }
  return deg
}

noncomputable def bkProjTrunkDegSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, trunk, tw, W, u) args =>
    ⨆ (pq : ℕ) (ptrunk : ℕ),
      ⌜args = [pq, tw, W, ptrunk, u] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ trunk.length = buf.getD 0 0 ∧ u < buf.getD 0 0 ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list ptrunk trunk
  post := fun (buf, trunk, tw, W, u) args r =>
    ⨆ (pq : ℕ) (ptrunk : ℕ),
      ⌜args = [pq, tw, W, ptrunk, u] ∧ r = bufTrunkDeg buf trunk tw W u (buf.getD 0 0)⌝ *
        Assn.list pq buf * Assn.list ptrunk trunk

theorem bkProjTrunkDeg_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjTrunkDeg) :
    Meets ws prog f ((bkProjTrunkDegSpec ws).withCost fun (buf, _, _, _, _) _ =>
      55 * buf.getD 0 0 + 45) := by
  sep_enter ⟨buf, trunk, tw, W, u⟩ with hlen hmM htr_len hu hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  sep_step; sep_step; subst hstride; sep_step
  sep_for (fun c =>
    ⟨[pq, tw, W, ptrunk, u, buf[0]'hlen_pos, W + 2 * tw + 6, bufTrunkDeg buf trunk tw W u c, c],
     c ≤ buf.getD 0 0,
     40 * (buf.getD 0 0 - c) + 4,
     [Assn.list pq buf, Assn.list ptrunk trunk]⟩)
  · have hhi' : c < buf.getD 0 0 := hget0 ▸ hhi
    have hend : 1 + c * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
      rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
    have hc_idx : c * (W + 2 * tw + 6) + 1 < buf.length := by unfold bkNodeWords at hend; wr_omega
    have htr_getD : trunk[c]'(by wr_omega) = trunk.getD c 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpar_getD : buf[c * (W + 2 * tw + 6) + 1]'hc_idx = buf.getD (1 + c * bkNodeWords tw W) 0 := by
      rw [← List.getD_eq_getElem _ _ hc_idx]; congr 1; unfold bkNodeWords; wr_omega
    have hdeg_le := bufTrunkDeg_le buf trunk tw W u c
    have hsucc := bufTrunkDeg_succ buf trunk tw W u c
    sep_step
    · sep_step
      · have hdeg_n : bufTrunkDeg buf trunk tw W u (c + 1) = bufTrunkDeg buf trunk tw W u c + 1 := by
          rw [hsucc, ite_eq_left ⟨by rw [← htr_getD]; exact hcond, by rw [← hpar_getD]; exact hcond_1⟩]
        sep_run
      · have hdeg_n : bufTrunkDeg buf trunk tw W u (c + 1) = bufTrunkDeg buf trunk tw W u c := by
          rw [hsucc, ite_eq_right (fun h => by rw [← hpar_getD] at h; exact hcond_1 h.2), Nat.add_zero]
        sep_run
    · have hdeg_n : bufTrunkDeg buf trunk tw W u (c + 1) = bufTrunkDeg buf trunk tw W u c := by
        rw [hsucc, ite_eq_right (fun h => by rw [← htr_getD] at h; exact hcond h.1), Nat.add_zero]
      sep_run
  · rw [hget0]; sep_run

/-- Critical-node indicator array `projCritList buf term trunk tw W k`. -/
def BufIsCrit (buf term trunk : List ℕ) (tw W u : ℕ) : Prop :=
  trunk.getD u 0 = 1 ∧ (term.getD u 0 = 1 ∨ 2 ≤ bufTrunkDeg buf trunk tw W u (buf.getD 0 0))

noncomputable def projCritList (buf term trunk : List ℕ) (tw W k : ℕ) : List ℕ :=
  (List.range k).map fun u => if BufIsCrit buf term trunk tw W u then 1 else 0

lemma projCritList_length (buf term trunk : List ℕ) (tw W k : ℕ) :
    (projCritList buf term trunk tw W k).length = k := by simp [projCritList]

wram_def bkProjMarkCrit (trunkDegP : ℕ) (pq, tw, W, pterm, ptrunk, pcrit) {
  m := mem[pq]
  for u in 0 .. m {
    if mem[ptrunk + u] == 0 {
      mem[pcrit + u] := 0
    } else {
      if mem[pterm + u] == 1 {
        mem[pcrit + u] := 1
      } else {
        d := trunkDegP(pq, tw, W, ptrunk, u)
        if 1 < d {
          mem[pcrit + u] := 1
        } else {
          mem[pcrit + u] := 0
        }
      }
    }
    skip
  }
  return 0
}

noncomputable def bkProjMarkCritSpec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (buf, term, trunk, tw, W) args =>
    ⨆ (pq : ℕ) (pterm : ℕ) (ptrunk : ℕ) (pcrit : ℕ),
      ⌜args = [pq, tw, W, pterm, ptrunk, pcrit] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ term.length = buf.getD 0 0 ∧ trunk.length = buf.getD 0 0 ∧
        (∀ x ∈ trunk, x ≤ 1) ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list pterm term * Assn.list ptrunk trunk * Assn.block pcrit (buf.getD 0 0)
  post := fun (buf, term, trunk, tw, W) args r =>
    ⨆ (pq : ℕ) (pterm : ℕ) (ptrunk : ℕ) (pcrit : ℕ),
      ⌜args = [pq, tw, W, pterm, ptrunk, pcrit] ∧ r = 0⌝ *
        Assn.list pq buf * Assn.list pterm term * Assn.list ptrunk trunk *
        Assn.list pcrit (projCritList buf term trunk tw W (buf.getD 0 0))

theorem bkProjMarkCrit_meets {ws : ℕ} {prog : Program} {f trunkDegP : ℕ} {Tdeg : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjMarkCrit trunkDegP))
    (hdeg : Meets ws prog trunkDegP ((bkProjTrunkDegSpec ws).withCost fun x _ => Tdeg (x.1.getD 0 0))) :
    Meets ws prog f ((bkProjMarkCritSpec ws).withCost fun (buf, _, _, _, _) _ =>
      buf.getD 0 0 * (Tdeg (buf.getD 0 0) + 52) + 40) := by
  sep_enter ⟨buf, term, trunk, tw, W⟩ with hlen hmM hte_len htr_len htr01 hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  sep_step
  sep_for (fun u (d0 : ℕ) =>
    ⟨[pq, tw, W, pterm, ptrunk, pcrit, buf[0]'hlen_pos, u, d0],
     u ≤ buf.getD 0 0,
     (buf.getD 0 0 - u) * (Tdeg (buf.getD 0 0) + 40) + 4,
     [Assn.list pq buf, Assn.list pterm term, Assn.list ptrunk trunk,
      Assn.list pcrit (projCritList buf term trunk tw W u),
      Assn.block (pcrit + u) (buf.getD 0 0 - u)]⟩) with d0
  · have hhi' : u < buf.getD 0 0 := hget0 ▸ hhi
    have hmul_c : (buf.getD 0 0 - u) * (Tdeg (buf.getD 0 0) + 40) =
        (Tdeg (buf.getD 0 0) + 40) + (buf.getD 0 0 - (u + 1)) * (Tdeg (buf.getD 0 0) + 40) := by
      conv_lhs => rw [show buf.getD 0 0 - u = 1 + (buf.getD 0 0 - (u + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    have htr_getD : trunk[u]'(by wr_omega) = trunk.getD u 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hte_getD : term[u]'(by wr_omega) = term.getD u 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htr_u01 : trunk[u]'(by wr_omega) ≤ 1 := htr01 _ (List.getElem_mem (by wr_omega))
    sep_apply (show Assn.block (pcrit + u) (buf.getD 0 0 - u) =
      ⨆ x : ℕ, ((pcrit + u) ↦ x) * Assn.block (pcrit + u + 1) (buf.getD 0 0 - (u + 1)) from by
        rw [show buf.getD 0 0 - u = (buf.getD 0 0 - (u + 1)) + 1 by wr_omega, Assn.block_succ])
    sep_step
    · -- `trunk[u] = 0`
      have hnot : ¬ BufIsCrit buf term trunk tw W u := fun h => by have h1 := h.1; rw [← htr_getD] at h1; wr_omega
      sep_step
      have happ : Assn.list pcrit (projCritList buf term trunk tw W u) * ((pcrit + u) ↦ 0) =
          Assn.list pcrit (projCritList buf term trunk tw W (u + 1)) := by
        rw [show pcrit + u = pcrit + (projCritList buf term trunk tw W u).length by rw [projCritList_length],
          ← Assn.list_singleton, ← Assn.list_append]
        congr 1; simp [projCritList, List.range_succ, hnot]
      sep_apply happ; sep_run
    · -- `trunk[u] = 1`
      have htr1 : trunk.getD u 0 = 1 := by rw [← htr_getD]; wr_omega
      sep_step
      · -- `term[u] = 1`
        have hok : BufIsCrit buf term trunk tw W u := ⟨htr1, Or.inl (by rw [← hte_getD]; exact hcond_1)⟩
        sep_step
        have happ : Assn.list pcrit (projCritList buf term trunk tw W u) * ((pcrit + u) ↦ 1) =
            Assn.list pcrit (projCritList buf term trunk tw W (u + 1)) := by
          rw [show pcrit + u = pcrit + (projCritList buf term trunk tw W u).length by rw [projCritList_length],
            ← Assn.list_singleton, ← Assn.list_append]
          congr 1; simp [projCritList, List.range_succ, hok]
        sep_apply happ; sep_run
      · -- `term[u] ≠ 1`: call `trunkDegP`
        sep_step
        sep_step
        sep_step
        · rw [hd] at hcond_2
          have hok : BufIsCrit buf term trunk tw W u := ⟨htr1, Or.inr (by wr_omega)⟩
          sep_step
          have happ : Assn.list pcrit (projCritList buf term trunk tw W u) * ((pcrit + u) ↦ 1) =
              Assn.list pcrit (projCritList buf term trunk tw W (u + 1)) := by
            rw [show pcrit + u = pcrit + (projCritList buf term trunk tw W u).length by rw [projCritList_length],
              ← Assn.list_singleton, ← Assn.list_append]
            congr 1; simp [projCritList, List.range_succ, hok]
          sep_apply happ; sep_run
        · rw [hd] at hcond_2
          have hnot : ¬ BufIsCrit buf term trunk tw W u := by
            rintro ⟨_, ht | hd'⟩
            · rw [← hte_getD] at ht; exact hcond_1 ht
            · wr_omega
          sep_step
          have happ : Assn.list pcrit (projCritList buf term trunk tw W u) * ((pcrit + u) ↦ 0) =
              Assn.list pcrit (projCritList buf term trunk tw W (u + 1)) := by
            rw [show pcrit + u = pcrit + (projCritList buf term trunk tw W u).length by rw [projCritList_length],
              ← Assn.list_singleton, ← Assn.list_append]
            congr 1; simp [projCritList, List.range_succ, hnot]
          sep_apply happ; sep_run
  · have h0b : buf.getD 0 0 - buf[0]'hlen_pos = 0 := by wr_omega
    rw [h0b, Assn.block_zero, hget0]
    sep_run
  · simp only [projCritList, List.range_zero, List.map_nil, Assn.list_nil, Nat.sub_zero, one_mul, hget0]
    refine Assn.credits_le_gc ?_
    push_cast
    have hrew : (buf.getD 0 0 : ℤ) * ((Tdeg (buf.getD 0 0) : ℤ) + 52) -
        (buf.getD 0 0 : ℤ) * ((Tdeg (buf.getD 0 0) : ℤ) + 40) = 12 * (buf.getD 0 0 : ℤ) := by ring
    wr_linarith

/-- Checks `BufAlphaSubEq buf sub tw W p u`: `∀ k < W + 1, sub[k] = 1 → alpha[p][k] = alpha[u][k]`. -/
def BufAlphaSubEq (buf sub : List ℕ) (tw W p u : ℕ) : Prop :=
  ∀ k < W + 1, sub.getD k 0 = 1 →
    buf.getD (1 + p * bkNodeWords tw W + 1 + k) 0 = buf.getD (1 + u * bkNodeWords tw W + 1 + k) 0

wram_def bkProjAlphaSubEq (pq, tw, W, psub, p, u) {
  stride := W + 2 * tw + 6
  bp := 1 + p * stride + 1
  bu := 1 + u * stride + 1
  for k in 0 .. W + 1 {
    if mem[psub + k] == 1 {
      if mem[pq + bp + k] == mem[pq + bu + k] {
        skip
      } else {
        return 0
      }
    }
  }
  return 1
}

noncomputable def bkProjAlphaSubEqSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, tw, W, p, u) args =>
    ⨆ (pq : ℕ) (psub : ℕ),
      ⌜args = [pq, tw, W, psub, p, u] ∧ buf.length = bkStateWords tw W ∧ sub.length = W + 1 ∧
        p < bkMaxNodes W ∧ u < bkMaxNodes W ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub
  post := fun (buf, sub, tw, W, p, u) args r =>
    ⨆ (pq : ℕ) (psub : ℕ),
      ⌜args = [pq, tw, W, psub, p, u] ∧ r = if BufAlphaSubEq buf sub tw W p u then 1 else 0⌝ *
        Assn.list pq buf * Assn.list psub sub

theorem bkProjAlphaSubEq_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjAlphaSubEq) :
    Meets ws prog f ((bkProjAlphaSubEqSpec ws).withCost fun (_, _, _, W, _, _) _ =>
      55 * (W + 1) + 45) := by
  sep_enter ⟨buf, sub, tw, W, p, u⟩ with hlen hsub_len hpM huM hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hendP : 1 + p * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [hlen]; exact bkNode_end_le_stateWords hpM
  have hendU : 1 + u * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [hlen]; exact bkNode_end_le_stateWords huM
  wr_set bpV := 1 + p * (W + 2 * tw + 6) + 1
  wr_set buV := 1 + u * (W + 2 * tw + 6) + 1
  have hbpV_end : bpV + (W + 1) ≤ buf.length := by dsimp only [bpV]; unfold bkNodeWords at hendP; wr_omega
  have hbuV_end : buV + (W + 1) ≤ buf.length := by dsimp only [buV]; unfold bkNodeWords at hendU; wr_omega
  sep_step; subst hstride
  sep_step; change _ at hbp
  sep_step; change _ at hbu
  rw [show 1 + p * (W + 2 * tw + 6) + 1 = bpV from rfl] at hbp
  rw [show 1 + u * (W + 2 * tw + 6) + 1 = buV from rfl] at hbu
  subst hbp; subst hbu
  sep_for (fun k =>
    ⟨[pq, tw, W, psub, p, u, W + 2 * tw + 6, bpV, buV, k],
     k ≤ W + 1 ∧ ∀ j < k, sub.getD j 0 = 1 →
       buf.getD (bpV + j) 0 = buf.getD (buV + j) 0,
     40 * (W + 1 - k) + 4,
     [Assn.list pq buf, Assn.list psub sub]⟩)
  · have hsub_getD : sub[k]'(by wr_omega) = sub.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hp_idx : bpV + k < buf.length := by wr_omega
    have hu_idx : buV + k < buf.length := by wr_omega
    have ha1_getD : buf[bpV + k]'hp_idx = buf.getD (bpV + k) 0 := (List.getD_eq_getElem _ _ hp_idx).symm
    have ha2_getD : buf[buV + k]'hu_idx = buf.getD (buV + k) 0 := (List.getD_eq_getElem _ _ hu_idx).symm
    sep_step
    · sep_step
      · sep_run
        intro j hj hsj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_1 j hlt hsj
        · rw [← ha1_getD, ← ha2_getD]; exact hcond_1
      · have hnot : ¬ BufAlphaSubEq buf sub tw W p u := fun h => by
          have := h k hhi (by rw [← hsub_getD]; exact hcond)
          change buf.getD (bpV + k) 0 = buf.getD (buV + k) 0 at this
          rw [← ha1_getD, ← ha2_getD] at this; exact hcond_1 this
        sep_run
    · sep_run
      intro j hj hsj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hinv_1 j hlt hsj
      · rw [← hsub_getD] at hsj; exact absurd hsj hcond
  · have hok : BufAlphaSubEq buf sub tw W p u := hinv_1
    sep_run

/-- Segment-head predicate and array `projHeadList buf sub trunk crit tw W k`. -/
def BufIsHead (buf sub trunk crit : List ℕ) (tw W u : ℕ) : Prop :=
  let p := buf.getD (1 + u * bkNodeWords tw W) 0
  trunk.getD u 0 = 1 ∧
    (crit.getD u 0 = 1 ∨
      (p ≠ 0 ∧ (crit.getD (p - 1) 0 = 1 ∨ ¬ BufAlphaSubEq buf sub tw W (p - 1) u)))

noncomputable def projHeadList (buf sub trunk crit : List ℕ) (tw W k : ℕ) : List ℕ :=
  (List.range k).map fun u => if BufIsHead buf sub trunk crit tw W u then 1 else 0

lemma projHeadList_length (buf sub trunk crit : List ℕ) (tw W k : ℕ) :
    (projHeadList buf sub trunk crit tw W k).length = k := by simp [projHeadList]

wram_def bkProjMarkHeads (alphaSubEqP : ℕ) (pq, tw, W, psub, ptrunk, pcrit, phead) {
  m := mem[pq]
  stride := W + 2 * tw + 6
  for u in 0 .. m {
    if mem[ptrunk + u] == 0 {
      mem[phead + u] := 0
    } else {
      if mem[pcrit + u] == 1 {
        mem[phead + u] := 1
      } else {
        p := mem[pq + 1 + u * stride]
        if p == 0 {
          mem[phead + u] := 0
        } else {
          if mem[pcrit + (p - 1)] == 1 {
            mem[phead + u] := 1
          } else {
            eq := alphaSubEqP(pq, tw, W, psub, p - 1, u)
            if eq == 0 {
              mem[phead + u] := 1
            } else {
              mem[phead + u] := 0
            }
          }
        }
      }
    }
    skip
  }
  return 0
}

noncomputable def bkProjMarkHeadsSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (buf, sub, trunk, crit, tw, W) args =>
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (pcrit : ℕ) (phead : ℕ),
      ⌜args = [pq, tw, W, psub, ptrunk, pcrit, phead] ∧ buf.length = bkStateWords tw W ∧
        sub.length = W + 1 ∧ buf.getD 0 0 ≤ bkMaxNodes W ∧
        BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0) ∧
        trunk.length = buf.getD 0 0 ∧ crit.length = buf.getD 0 0 ∧
        (∀ x ∈ trunk, x ≤ 1) ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.list ptrunk trunk * Assn.list pcrit crit *
        Assn.block phead (buf.getD 0 0)
  post := fun (buf, sub, trunk, crit, tw, W) args r =>
    ⨆ (pq : ℕ) (psub : ℕ) (ptrunk : ℕ) (pcrit : ℕ) (phead : ℕ),
      ⌜args = [pq, tw, W, psub, ptrunk, pcrit, phead] ∧ r = 0⌝ *
        Assn.list pq buf * Assn.list psub sub * Assn.list ptrunk trunk * Assn.list pcrit crit *
        Assn.list phead (projHeadList buf sub trunk crit tw W (buf.getD 0 0))

theorem bkProjMarkHeads_meets {ws : ℕ} {prog : Program} {f alphaSubEqP : ℕ} {Teq : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkProjMarkHeads alphaSubEqP))
    (heq : Meets ws prog alphaSubEqP ((bkProjAlphaSubEqSpec ws).withCost fun x _ => Teq x.2.2.2.1)) :
    Meets ws prog f ((bkProjMarkHeadsSpec ws).withCost fun (buf, _, _, _, _, W) _ =>
      buf.getD 0 0 * (Teq W + 75) + 45) := by
  sep_enter ⟨buf, sub, trunk, crit, tw, W⟩ with hlen hsub_len hmM hpb htr_len hcr_len htr01 hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  sep_step; sep_step; subst hstride
  sep_for (fun u (t : ℕ × ℕ) =>
    ⟨[pq, tw, W, psub, ptrunk, pcrit, phead, buf[0]'hlen_pos, W + 2 * tw + 6, u, t.1, t.2],
     u ≤ buf.getD 0 0,
     (buf.getD 0 0 - u) * (Teq W + 62) + 4,
     [Assn.list pq buf, Assn.list psub sub, Assn.list ptrunk trunk, Assn.list pcrit crit,
      Assn.list phead (projHeadList buf sub trunk crit tw W u),
      Assn.block (phead + u) (buf.getD 0 0 - u)]⟩) with ⟨p0, eq0⟩
  · have hhi' : u < buf.getD 0 0 := hget0 ▸ hhi
    have hmul_c : (buf.getD 0 0 - u) * (Teq W + 62) =
        (Teq W + 62) + (buf.getD 0 0 - (u + 1)) * (Teq W + 62) := by
      conv_lhs => rw [show buf.getD 0 0 - u = 1 + (buf.getD 0 0 - (u + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    have htr_getD : trunk[u]'(by wr_omega) = trunk.getD u 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hcr_getD : crit[u]'(by wr_omega) = crit.getD u 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htr_u01 : trunk[u]'(by wr_omega) ≤ 1 := htr01 _ (List.getElem_mem (by wr_omega))
    sep_apply (show Assn.block (phead + u) (buf.getD 0 0 - u) =
      ⨆ x : ℕ, ((phead + u) ↦ x) * Assn.block (phead + u + 1) (buf.getD 0 0 - (u + 1)) from by
        rw [show buf.getD 0 0 - u = (buf.getD 0 0 - (u + 1)) + 1 by wr_omega, Assn.block_succ])
    sep_step
    · have hnot : ¬ BufIsHead buf sub trunk crit tw W u := fun h => by have h1 := h.1; rw [← htr_getD] at h1; wr_omega
      sep_step
      have happ : Assn.list phead (projHeadList buf sub trunk crit tw W u) * ((phead + u) ↦ 0) =
          Assn.list phead (projHeadList buf sub trunk crit tw W (u + 1)) := by
        rw [show phead + u = phead + (projHeadList buf sub trunk crit tw W u).length by rw [projHeadList_length],
          ← Assn.list_singleton, ← Assn.list_append]
        congr 1; simp [projHeadList, List.range_succ, hnot]
      sep_apply happ; sep_run
    · have htr1 : trunk.getD u 0 = 1 := by rw [← htr_getD]; wr_omega
      sep_step
      · have hok : BufIsHead buf sub trunk crit tw W u := ⟨htr1, Or.inl (by rw [← hcr_getD]; exact hcond_1)⟩
        sep_step
        have happ : Assn.list phead (projHeadList buf sub trunk crit tw W u) * ((phead + u) ↦ 1) =
            Assn.list phead (projHeadList buf sub trunk crit tw W (u + 1)) := by
          rw [show phead + u = phead + (projHeadList buf sub trunk crit tw W u).length by rw [projHeadList_length],
            ← Assn.list_singleton, ← Assn.list_append]
          congr 1; simp [projHeadList, List.range_succ, hok]
        sep_apply happ; sep_run
      · have hend : 1 + u * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
          rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
        have hp_idx : u * (W + 2 * tw + 6) + 1 < buf.length := by unfold bkNodeWords at hend; wr_omega
        sep_step
        sep_step
        have hp_getD : p = buf.getD (1 + u * bkNodeWords tw W) 0 := by
          rw [hp_1, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
        sep_step
        · have hnot : ¬ BufIsHead buf sub trunk crit tw W u := by
            rintro ⟨_, hc | ⟨hpne, _⟩⟩
            · rw [← hcr_getD] at hc; exact hcond_1 hc
            · rw [← hp_getD] at hpne; exact hpne hcond_2
          sep_step
          have happ : Assn.list phead (projHeadList buf sub trunk crit tw W u) * ((phead + u) ↦ 0) =
              Assn.list phead (projHeadList buf sub trunk crit tw W (u + 1)) := by
            rw [show phead + u = phead + (projHeadList buf sub trunk crit tw W u).length by rw [projHeadList_length],
              ← Assn.list_singleton, ← Assn.list_append]
            congr 1; simp [projHeadList, List.range_succ, hnot]
          sep_apply happ; sep_run
        · have hp_le : p ≤ buf.getD 0 0 := by
            rw [hp_getD]
            by_cases hu0 : u = 0
            · exfalso; rw [hu0, Nat.zero_mul, Nat.add_zero] at hp_getD; rw [hpb.2.1] at hp_getD; exact hcond_2 hp_getD
            · exact (hpb.2.2 u (by wr_omega) hhi').2
          have hcrp_getD : crit[p - 1]'(by wr_omega) = crit.getD (p - 1) 0 :=
            (List.getD_eq_getElem _ _ (by wr_omega)).symm
          sep_step
          · have hok : BufIsHead buf sub trunk crit tw W u :=
              ⟨htr1, Or.inr ⟨by rw [← hp_getD]; exact hcond_2,
                Or.inl (by rw [← hp_getD, ← hcrp_getD]; exact hcond_3)⟩⟩
            sep_step
            have happ : Assn.list phead (projHeadList buf sub trunk crit tw W u) * ((phead + u) ↦ 1) =
                Assn.list phead (projHeadList buf sub trunk crit tw W (u + 1)) := by
              rw [show phead + u = phead + (projHeadList buf sub trunk crit tw W u).length by rw [projHeadList_length],
                ← Assn.list_singleton, ← Assn.list_append]
              congr 1; simp [projHeadList, List.range_succ, hok]
            sep_apply happ; sep_run
          · sep_step
            sep_step
            sep_step
            · rw [heq_1] at hcond_4
              have hneq : ¬ BufAlphaSubEq buf sub tw W (p - 1) u := fun h => by simp [h] at hcond_4
              have hok : BufIsHead buf sub trunk crit tw W u :=
                ⟨htr1, Or.inr ⟨by rw [← hp_getD]; exact hcond_2, Or.inr (by rw [← hp_getD]; exact hneq)⟩⟩
              sep_step
              have happ : Assn.list phead (projHeadList buf sub trunk crit tw W u) * ((phead + u) ↦ 1) =
                  Assn.list phead (projHeadList buf sub trunk crit tw W (u + 1)) := by
                rw [show phead + u = phead + (projHeadList buf sub trunk crit tw W u).length by rw [projHeadList_length],
                  ← Assn.list_singleton, ← Assn.list_append]
                congr 1; simp [projHeadList, List.range_succ, hok]
              sep_apply happ; sep_run
            · rw [heq_1] at hcond_4
              have heqa : BufAlphaSubEq buf sub tw W (p - 1) u := by
                by_contra hno; rw [ite_eq_right hno] at hcond_4; exact hcond_4 rfl
              have hnot : ¬ BufIsHead buf sub trunk crit tw W u := by
                rintro ⟨_, hc | ⟨_, hcp | hneq⟩⟩
                · rw [← hcr_getD] at hc; exact hcond_1 hc
                · rw [← hp_getD, ← hcrp_getD] at hcp; exact hcond_3 hcp
                · rw [← hp_getD] at hneq; exact hneq heqa
              sep_step
              have happ : Assn.list phead (projHeadList buf sub trunk crit tw W u) * ((phead + u) ↦ 0) =
                  Assn.list phead (projHeadList buf sub trunk crit tw W (u + 1)) := by
                rw [show phead + u = phead + (projHeadList buf sub trunk crit tw W u).length by rw [projHeadList_length],
                  ← Assn.list_singleton, ← Assn.list_append]
                congr 1; simp [projHeadList, List.range_succ, hnot]
              sep_apply happ; sep_run
  · have h0b : buf.getD 0 0 - buf[0]'hlen_pos = 0 := by wr_omega
    rw [h0b, Assn.block_zero, hget0]
    sep_run
  · simp only [projHeadList, List.range_zero, List.map_nil, Assn.list_nil, Nat.sub_zero, one_mul, hget0]
    refine Assn.credits_le_gc ?_
    push_cast
    have hrew : (buf.getD 0 0 : ℤ) * ((Teq W : ℤ) + 75) - (buf.getD 0 0 : ℤ) * ((Teq W : ℤ) + 62) =
        13 * (buf.getD 0 0 : ℤ) := by ring
    wr_linarith

/-- Pure model of ordered segment heads `heads[0..m'-1]` and inverse map `headIdx[0..m-1]`. -/
def projOrderedHeads (head : List ℕ) (r k : ℕ) : List ℕ :=
  r :: (List.range k).filter fun u => decide (head.getD u 0 = 1 ∧ u ≠ r)

def projHeadIdx (head : List ℕ) (m r k : ℕ) (initIdx : List ℕ) : List ℕ :=
  (List.range m).map fun u =>
    if u = r then 0
    else if u < k ∧ head.getD u 0 = 1 then
      (projOrderedHeads head r k).idxOf u
    else initIdx.getD u 0

lemma projOrderedHeads_length_le {head : List ℕ} {r k : ℕ} (hr : r < k) :
    (projOrderedHeads head r k).length ≤ k := by
  have hsub : ((List.range k).filter fun u => decide (head.getD u 0 = 1 ∧ u ≠ r)).length ≤
      ((List.range k).filter fun u => decide (u ≠ r)).length := by
    have hle : ∀ l : List ℕ, (l.filter fun u => decide (head.getD u 0 = 1 ∧ u ≠ r)).length ≤
        (l.filter fun u => decide (u ≠ r)).length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons]
        split_ifs <;> simp_all <;> wr_omega
    exact hle _
  have hcnt : ((List.range k).filter fun u => decide (u ≠ r)).length + 1 = k := by
    have h1 := List.length_eq_length_filter_add (fun u => decide (u ≠ r)) (l := List.range k)
    have h2 : ((List.range k).filter fun u => !decide (u ≠ r)) = [r] := by
      have hnd := (List.nodup_range (n := k)).filter (fun u => !decide (u ≠ r))
      have hmem : ∀ x, x ∈ (List.range k).filter (fun u => !decide (u ≠ r)) ↔ x = r := by
        intro x; simp only [List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, ne_eq, not_not]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
      cases hL : (List.range k).filter (fun u => !decide (u ≠ r)) with
      | nil => have := (hmem r).mpr rfl; rw [hL] at this; cases this
      | cons a as =>
        have ha : a = r := (hmem a).mp (by rw [hL]; exact List.mem_cons_self)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b = a := (hmem b).mp (by rw [hL]; simp)
          rw [hL, hb] at hnd; simp at hnd
    rw [h2] at h1; simp only [List.length_range, List.length_singleton] at h1; wr_omega
  simp only [projOrderedHeads, List.length_cons]
  wr_omega

lemma projHeadIdx_length (head : List ℕ) (m r k : ℕ) (initIdx : List ℕ) :
    (projHeadIdx head m r k initIdx).length = m := by simp [projHeadIdx]

wram_def bkProjOrderHeads (m, r, phead, pheads, pheadIdx) {
  mem[pheads] := r
  mem[pheadIdx + r] := 0
  cnt := 1
  for u in 0 .. m {
    if mem[phead + u] == 1 {
      if u == r {
        skip
      } else {
        mem[pheads + cnt] := u
        mem[pheadIdx + u] := cnt
        cnt := cnt + 1
      }
    }
    skip
  }
  return cnt
}

def bkProjOrderHeadsSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (head, m, r) args =>
    ⨆ (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ),
      ⌜args = [m, r, phead, pheads, pheadIdx] ∧ head.length = m ∧ r < m ∧ head.getD r 0 = 1 ∧
        m + 16 < 2 ^ ws⌝ *
        Assn.list phead head * Assn.block pheads m * Assn.block pheadIdx m
  post := fun (head, m, r) args cnt =>
    ⨆ (phead : ℕ) (pheads : ℕ) (pheadIdx : ℕ) (hIdx : List ℕ),
      ⌜args = [m, r, phead, pheads, pheadIdx] ∧
        cnt = (projOrderedHeads head r m).length ∧ cnt ≤ m ∧ hIdx.length = m ∧
        (∀ u < m, head.getD u 0 = 1 → hIdx.getD u 0 = (projOrderedHeads head r m).idxOf u)⌝ *
        Assn.list phead head * Assn.list pheads (projOrderedHeads head r m) *
        Assn.block (pheads + cnt) (m - cnt) * Assn.list pheadIdx hIdx

theorem bkProjOrderHeads_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkProjOrderHeads) :
    Meets ws prog f ((bkProjOrderHeadsSpec ws).withCost fun (_, m, _) _ => 50 * m + 45) := by
  sep_enter ⟨head, m, r⟩ with hlen hr hr1 hws
  sep_words
  sep_apply (show Assn.block pheads m =
    ⨆ x : ℕ, (pheads ↦ x) * Assn.block (pheads + 1) (m - 1) from by
      conv_lhs => rw [show m = (m - 1) + 1 by wr_omega, Assn.block_succ])
  sep_apply (show Assn.block pheadIdx m =
    ⨆ initIdx : List ℕ, ⌜initIdx.length = m⌝ * Assn.list pheadIdx initIdx from rfl)
  sep_step
  sep_step
  sep_step
  have hinit_eq : initIdx.set r 0 = projHeadIdx head m r 0 initIdx := by
    apply List.ext_getElem (by simp [projHeadIdx, h])
    intro j hj1 hj2
    have hjm : j < m := by simp [projHeadIdx] at hj2; exact hj2
    simp only [projHeadIdx, List.getElem_map, List.getElem_range, Nat.not_lt_zero, false_and, ↓reduceIte]
    by_cases hjr : j = r
    · subst hjr; rw [List.getElem_set_self, ite_eq_left rfl]
    · rw [List.getElem_set_ne (Ne.symm hjr), ite_eq_right hjr, List.getD_eq_getElem _ _ (by wr_omega)]
  have hsingle : (pheads ↦ r) = Assn.list pheads (projOrderedHeads head r 0) := by
    simp [projOrderedHeads]
  have hlen0 : (projOrderedHeads head r 0).length = 1 := rfl
  sep_apply hsingle
  rw [hinit_eq]
  sep_for (fun u =>
    ⟨[m, r, phead, pheads, pheadIdx, (projOrderedHeads head r u).length, u],
     u ≤ m ∧ (projOrderedHeads head r u).length ≤ if r < u then u else u + 1,
     35 * (m - u) + 4,
     [Assn.list phead head,
      Assn.list pheads (projOrderedHeads head r u),
      Assn.block (pheads + (projOrderedHeads head r u).length) (m - (projOrderedHeads head r u).length),
      Assn.list pheadIdx (projHeadIdx head m r u initIdx)]⟩)
  · have hgetD : head.getD u 0 = head[u]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step
    · sep_step
      · -- `u = r`
        have hord : projOrderedHeads head r (u + 1) = projOrderedHeads head r u := by
          simp [projOrderedHeads, List.range_succ, hcond_1]
        have hlen_eq : (projOrderedHeads head r (u + 1)).length = (projOrderedHeads head r u).length := by rw [hord]
        have hidx : projHeadIdx head m r (u + 1) initIdx = projHeadIdx head m r u initIdx := by
          apply List.ext_getElem (by simp [projHeadIdx])
          intro j _ hj2; simp only [projHeadIdx, List.length_map, List.length_range] at hj2
          simp only [projHeadIdx, List.getElem_map, List.getElem_range, hord]
          by_cases hjr : j = r
          · simp [hjr]
          · simp only [hjr, ↓reduceIte]
            have hiff : (j < u + 1 ∧ head.getD j 0 = 1) ↔ (j < u ∧ head.getD j 0 = 1) := by
              constructor
              · rintro ⟨hju, h1⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hju) with hlt | rfl
                · exact ⟨hlt, h1⟩
                · exact absurd hcond_1 hjr
              · rintro ⟨hju, h1⟩; exact ⟨by wr_omega, h1⟩
            by_cases hjm : j < u ∧ head.getD j 0 = 1
            · rw [ite_eq_left (hiff.mpr hjm), ite_eq_left hjm]
            · rw [ite_eq_right (mt hiff.mp hjm), ite_eq_right hjm]
        rw [← hord, ← hidx]
        sep_run
        rw [hlen_eq]; split_ifs at hinv_1 ⊢ <;> wr_omega
      · -- `head[u] = 1` and `u ≠ r`: append `u`!
        have hcnt_lt : (projOrderedHeads head r u).length < m := by
          by_cases hru : r < u
          · rw [ite_eq_left hru] at hinv_1; wr_omega
          · have hlt : u < r := by wr_omega
            rw [ite_eq_right hru] at hinv_1; wr_omega
        have hu_h1 : head.getD u 0 = 1 := hgetD.trans hcond
        have hord : projOrderedHeads head r (u + 1) = projOrderedHeads head r u ++ [u] := by
          simp only [projOrderedHeads, List.range_succ, List.filter_append, List.filter_cons,
            List.filter_nil, List.cons_append]
          rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact ⟨hu_h1, hcond_1⟩)]
        have hidx_len : (projHeadIdx head m r u initIdx).length = m := projHeadIdx_length _ _ _ _ _
        have hidx_set : (projHeadIdx head m r u initIdx).set u (projOrderedHeads head r u).length =
            projHeadIdx head m r (u + 1) initIdx := by
          apply List.ext_getElem (by simp [projHeadIdx])
          intro j _ hj2; simp only [projHeadIdx, List.length_map, List.length_range] at hj2
          by_cases hju : j = u
          · subst j
            rw [List.getElem_set_self]
            simp only [projHeadIdx, List.getElem_map, List.getElem_range, hcond_1, ↓reduceIte,
              Nat.lt_succ_self, hu_h1, and_self]
            have hu_not : u ∉ projOrderedHeads head r u := by
              simp only [projOrderedHeads, List.mem_cons, List.mem_filter, List.mem_range,
                decide_eq_true_eq]
              rintro (rfl | ⟨hlt, _, _⟩)
              · exact hcond_1 rfl
              · wr_omega
            rw [hord, List.idxOf_append_of_notMem hu_not, List.idxOf_cons_self, Nat.add_zero]
          · rw [List.getElem_set_ne (Ne.symm hju)]
            simp only [projHeadIdx, List.getElem_map, List.getElem_range]
            by_cases hjr : j = r
            · simp [hjr]
            · simp only [hjr, ↓reduceIte]
              have hiff : (j < u ∧ head.getD j 0 = 1) ↔ (j < u + 1 ∧ head.getD j 0 = 1) := by
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨by wr_omega, h2⟩
                · rintro ⟨h1, h2⟩
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | rfl
                  · exact ⟨hlt, h2⟩
                  · exact absurd rfl hju
              by_cases hjm : j < u ∧ head.getD j 0 = 1
              · rw [ite_eq_left hjm, ite_eq_left (hiff.mp hjm), hord]
                have hj_mem : j ∈ projOrderedHeads head r u := by
                  simp only [projOrderedHeads, List.mem_cons, List.mem_filter, List.mem_range,
                    decide_eq_true_eq]
                  exact Or.inr ⟨hjm.1, hjm.2, hjr⟩
                exact (List.idxOf_append_of_mem hj_mem).symm
              · rw [ite_eq_right hjm, ite_eq_right (mt hiff.mpr hjm)]
        sep_apply (show Assn.block (pheads + (projOrderedHeads head r u).length)
            (m - (projOrderedHeads head r u).length) =
          ⨆ x : ℕ, ((pheads + (projOrderedHeads head r u).length) ↦ x) *
            Assn.block (pheads + (projOrderedHeads head r u).length + 1)
              (m - ((projOrderedHeads head r u).length + 1)) from by
            rw [show m - (projOrderedHeads head r u).length =
              (m - ((projOrderedHeads head r u).length + 1)) + 1 by wr_omega, Assn.block_succ])
        sep_step -- unpack / seq_assoc
        sep_step -- mem[pheads + cnt] := u
        have happ : Assn.list pheads (projOrderedHeads head r u) *
            ((pheads + (projOrderedHeads head r u).length) ↦ u) =
            Assn.list pheads (projOrderedHeads head r (u + 1)) := by
          rw [← Assn.list_singleton, ← Assn.list_append, hord]
        have hlen_succ : (projOrderedHeads head r (u + 1)).length = (projOrderedHeads head r u).length + 1 := by
          rw [hord, List.length_append, List.length_singleton]
        sep_apply happ
        sep_step -- seq_assoc
        sep_step -- mem[pheadIdx + u] := cnt
        rw [hidx_set]
        sep_step -- cnt := cnt + 1
        have hblk : Assn.block (pheads + (projOrderedHeads head r u).length + 1)
            (m - ((projOrderedHeads head r u).length + 1)) =
            Assn.block (pheads + (projOrderedHeads head r (u + 1)).length)
              (m - (projOrderedHeads head r (u + 1)).length) := by
          rw [hlen_succ, Nat.add_assoc]
        sep_apply hblk
        sep_run
        rw [hlen_succ]; split_ifs at hinv_1 ⊢ <;> wr_omega
    · -- `head[u] ≠ 1`
      have hu_nh1 : head.getD u 0 ≠ 1 := fun h1 => hcond (hgetD.symm.trans h1)
      have hord : projOrderedHeads head r (u + 1) = projOrderedHeads head r u := by
        simp only [projOrderedHeads, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil]
        rw [ite_eq_right (by simp only [decide_eq_true_eq]; rintro ⟨h1, _⟩; exact hu_nh1 h1), List.append_nil]
      have hlen_eq : (projOrderedHeads head r (u + 1)).length = (projOrderedHeads head r u).length := by rw [hord]
      have hidx : projHeadIdx head m r (u + 1) initIdx = projHeadIdx head m r u initIdx := by
        apply List.ext_getElem (by simp [projHeadIdx])
        intro j _ hj2; simp only [projHeadIdx, List.length_map, List.length_range] at hj2
        simp only [projHeadIdx, List.getElem_map, List.getElem_range, hord]
        by_cases hjr : j = r
        · simp [hjr]
        · simp only [hjr, ↓reduceIte]
          have hiff : (j < u + 1 ∧ head.getD j 0 = 1) ↔ (j < u ∧ head.getD j 0 = 1) := by
            constructor
            · rintro ⟨h1, h2⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | rfl
              · exact ⟨hlt, h2⟩
              · exact absurd h2 hu_nh1
            · rintro ⟨h1, h2⟩; exact ⟨by wr_omega, h2⟩
          by_cases hjm : j < u ∧ head.getD j 0 = 1
          · rw [ite_eq_left (hiff.mpr hjm), ite_eq_left hjm]
          · rw [ite_eq_right (mt hiff.mp hjm), ite_eq_right hjm]
      rw [← hord, ← hidx]
      sep_run
      rw [hlen_eq]; split_ifs at hinv_1 ⊢ <;> wr_omega
  · sep_run
    · exact projOrderedHeads_length_le hr
    · exact projHeadIdx_length _ _ _ _ _
    · intro u hu hu1
      rw [List.getD_eq_getElem _ _ (by rw [projHeadIdx_length]; exact hu)]
      simp only [projHeadIdx, List.getElem_map, List.getElem_range]
      by_cases hur : u = r
      · subst hur; simp [projOrderedHeads]
      · simp only [hur, hu, hu1, ↓reduceIte, and_self]

end WramBKProjMark

end MinorDecomp.Dyn
