module

public import MinorDecomp.Dyn.WramPrefixData
public import MinorDecomp.Statement.Graph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Tree Decomposition Bag Decoder (`tdDecodeBags`)

Decodes the `encLists D.bags` prefix of `TreeDecomp.encode D` (returned by `LeanContract`) into
sorted, deduplicated flat bag arrays `(topBL[0..K), topBag[0..K*B0))` in
`O(D.encode.length · (B0 + 1) + K · (B0 + 1) + 1)` time, returning the pointer directly past
`encLists D.bags` (at `encPairs D.treeEdges`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section DecodeBagsMath

/-- Pure sorted deduplicated insertion into a strictly increasing list. -/
def insertSortedDedup : List ℕ → ℕ → List ℕ
  | [], v => [v]
  | x :: xs, v =>
    if v < x then v :: x :: xs
    else if v = x then x :: xs
    else x :: insertSortedDedup xs v

lemma mem_insertSortedDedup (xs : List ℕ) (v y : ℕ) :
    y ∈ insertSortedDedup xs v ↔ y = v ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSortedDedup]
  | cons x xs ih =>
    dsimp only [insertSortedDedup]
    split_ifs with h1 h2
    · simp [or_left_comm, or_comm]
    · subst h2; simp [or_comm, or_left_comm]
    · simp only [List.mem_cons, ih]; tauto

lemma pairwise_insertSortedDedup {xs : List ℕ} (hpw : xs.Pairwise (· < ·)) (v : ℕ) :
    (insertSortedDedup xs v).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSortedDedup]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx_lt, hxs_pw⟩
    dsimp only [insertSortedDedup]
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hx_lt, hxs_pw⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1
      · exact lt_trans h1 (hx_lt y hy')
    · exact List.pairwise_cons.mpr ⟨hx_lt, hxs_pw⟩
    · refine List.pairwise_cons.mpr ⟨?_, ih hxs_pw⟩
      intro y hy
      rcases (mem_insertSortedDedup xs v y).mp hy with rfl | hy'
      · wr_omega
      · exact hx_lt y hy'

lemma insertSortedDedup_eq_sort (raw : List ℕ) :
    raw.foldl insertSortedDedup [] = raw.toFinset.sort (· ≤ ·) := by
  have hmem : ∀ xs : List ℕ, ∀ y, y ∈ xs.foldl insertSortedDedup [] ↔ y ∈ xs := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a ih =>
      intro y
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_insertSortedDedup, ih,
        List.mem_append, List.mem_singleton]
      tauto
  have hpw : ∀ xs : List ℕ, (xs.foldl insertSortedDedup []).Pairwise (· < ·) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact pairwise_insertSortedDedup ih a
  have h1 := hpw raw
  have h2 : (raw.toFinset.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hset : ∀ y, y ∈ raw.foldl insertSortedDedup [] ↔ y ∈ raw.toFinset.sort (· ≤ ·) := fun y => by
    rw [hmem, Finset.mem_sort, List.mem_toFinset]
  have hperm := (List.perm_ext_iff_of_nodup (h1.imp (fun h => ne_of_lt h))
    (h2.imp (fun h => ne_of_lt h))).mpr hset
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (h1.imp (fun h => le_of_lt h)) (h2.imp (fun h => le_of_lt h))

/-- Position of the first element `≥ v` in `xs`. -/
def sortedInsPos : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, v => if x < v then 1 + sortedInsPos xs v else 0

lemma sortedInsPos_le_length (xs : List ℕ) (v : ℕ) : sortedInsPos xs v ≤ xs.length := by
  induction xs with
  | nil => simp [sortedInsPos]
  | cons x xs ih =>
    dsimp only [sortedInsPos, List.length_cons]
    split_ifs <;> wr_omega

lemma sortedInsPos_lt_spec {xs : List ℕ} {v : ℕ} :
    (∀ j < sortedInsPos xs v, xs.getD j 0 < v) ∧
    (sortedInsPos xs v < xs.length → v ≤ xs.getD (sortedInsPos xs v) 0) := by
  induction xs with
  | nil => simp [sortedInsPos]
  | cons x xs ih =>
    dsimp only [sortedInsPos, List.length_cons]
    split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa using hlt
        | succ j' => simpa using ih.1 j' (by wr_omega)
      · intro hp
        have h2 := ih.2 (by wr_omega)
        rw [show 1 + sortedInsPos xs v = sortedInsPos xs v + 1 by wr_omega]
        simpa using h2
    · refine ⟨fun j hj => by wr_omega, fun _ => by simpa using Nat.le_of_not_lt hlt⟩

lemma insertSortedDedup_eq_take_drop {xs : List ℕ} (hpw : xs.Pairwise (· < ·)) (v : ℕ) :
    let pos := sortedInsPos xs v
    insertSortedDedup xs v =
      if pos < xs.length ∧ xs.getD pos 0 = v then xs
      else xs.take pos ++ [v] ++ xs.drop pos := by
  induction xs with
  | nil => simp [insertSortedDedup, sortedInsPos]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx_lt, hxs_pw⟩
    dsimp only [insertSortedDedup, sortedInsPos]
    by_cases hvx : v < x
    · have hnot1 : ¬ x < v := by wr_omega
      have hne : x ≠ v := by wr_omega
      simp [hvx, hnot1, hne]
    · by_cases heq : v = x
      · subst heq
        simp
      · have hxv : x < v := by wr_omega
        have hsub := ih hxs_pw
        simp only [hvx, heq, hxv, ↓reduceIte]
        have hpos1 : 1 + sortedInsPos xs v = sortedInsPos xs v + 1 := by wr_omega
        rw [hpos1]
        have hiff : (sortedInsPos xs v + 1 < (x :: xs).length ∧ (x :: xs).getD (sortedInsPos xs v + 1) 0 = v) ↔
            (sortedInsPos xs v < xs.length ∧ xs.getD (sortedInsPos xs v) 0 = v) := by
          simp [List.length_cons]
        by_cases hc : sortedInsPos xs v < xs.length ∧ xs.getD (sortedInsPos xs v) 0 = v
        · have hc' := hiff.mpr hc
          dsimp only at hsub
          rw [if_pos hc] at hsub
          rw [if_pos hc', hsub]
        · have hc' : ¬ (sortedInsPos xs v + 1 < (x :: xs).length ∧ (x :: xs).getD (sortedInsPos xs v + 1) 0 = v) :=
            fun h => hc (hiff.mp h)
          dsimp only at hsub
          rw [if_neg hc] at hsub
          rw [if_neg hc', hsub]
          simp [List.take_succ_cons, List.drop_succ_cons]

/-- Suffix of `encLists bs` starting at bag `t`: `(bs.drop t).flatMap encList`. -/
def encBagsSuffix (bs : List (List ℕ)) (t : ℕ) : List ℕ :=
  (bs.drop t).flatMap encList

/-- Prefix of `encLists bs` before bag `t`: `bs.length :: (bs.take t).flatMap encList`. -/
def encBagsPrefix (bs : List (List ℕ)) (t : ℕ) : List ℕ :=
  bs.length :: (bs.take t).flatMap encList

lemma encLists_split_at (bs : List (List ℕ)) (t : ℕ) :
    encLists bs = encBagsPrefix bs t ++ encBagsSuffix bs t := by
  unfold encLists encBagsPrefix encBagsSuffix
  rw [List.cons_append, ← List.flatMap_append, List.take_append_drop]

lemma encBagsSuffix_cons {bs : List (List ℕ)} {t : ℕ} (ht : t < bs.length) :
    encBagsSuffix bs t = encList (bs[t]'ht) ++ encBagsSuffix bs (t + 1) := by
  unfold encBagsSuffix
  rw [List.drop_eq_getElem_cons ht, List.flatMap_cons]

end DecodeBagsMath

/-! ## Verified Word-RAM Bag Decoding Procedures (`tdDecodeBagsMod`) -/

section WramDecodeBags

/-- Inserts `v` into sorted deduplicated array `pRow[0..curLen)` (capacity `B0`), returning the
new length (`curLen` if `v` was already present, else `curLen + 1`). Runs in `O(curLen + 1)`. -/
wram_def tdSortInsertDedup (pRow, curLen, v) {
  pos := 0
  done := 0
  while done == 0 {
    if pos < curLen {
      x := mem[pRow + pos]
      if x < v {
        pos := pos + 1
      } else {
        done := 1
      }
    } else {
      done := 1
    }
  }
  if pos < curLen {
    x := mem[pRow + pos]
    if x == v {
      return curLen
    }
  }
  j := curLen
  while pos < j {
    prev := mem[pRow + (j - 1)]
    mem[pRow + j] := prev
    j := j - 1
  }
  mem[pRow + pos] := v
  return curLen + 1
}

def tdSortInsertDedupSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, B0, v) args =>
    ⨆ pRow : ℕ,
      ⌜args = [pRow, xs.length, v] ∧ xs.Pairwise (· < ·) ∧
        (insertSortedDedup xs v).length ≤ B0 ∧
        xs.length ≤ B0 ∧ pRow + B0 < 2 ^ ws ∧ B0 + 16 < 2 ^ ws ∧ v < 2 ^ ws⌝ *
      Assn.list pRow xs * Assn.block (pRow + xs.length) (B0 - xs.length)
  post := fun (xs, B0, v) args lenOut =>
    ⨆ pRow : ℕ,
      let res := insertSortedDedup xs v
      ⌜args = [pRow, xs.length, v] ∧ lenOut = res.length⌝ *
      Assn.list pRow res * Assn.block (pRow + res.length) (B0 - res.length)

private lemma block_pop_one_db (p k : ℕ) (h : 0 < k) :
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

/-- State of the rightward shift loop in `tdSortInsertDedup`: elements `j..xs.length-1` shifted
right by 1, with slot `j` holding a duplicate/garbage value. -/
def shiftList (xs : List ℕ) (j : ℕ) (pad : ℕ) : List ℕ :=
  xs.take j ++ [pad] ++ xs.drop j

lemma shiftList_length (xs : List ℕ) (j pad : ℕ) (hj : j ≤ xs.length) :
    (shiftList xs j pad).length = xs.length + 1 := by
  unfold shiftList
  simp [List.length_take, List.length_drop, Nat.min_eq_left hj]; wr_omega

lemma shiftList_set_step {xs : List ℕ} {j pad : ℕ} (hj_pos : 0 < j) (hj_le : j ≤ xs.length) :
    let cur := shiftList xs j pad
    cur.set j (cur.getD (j - 1) 0) = shiftList xs (j - 1) (xs[j - 1]'(by wr_omega)) := by
  intro cur
  apply List.ext_getElem
  · rw [List.length_set, shiftList_length _ _ _ hj_le, shiftList_length _ _ _ (by wr_omega)]
  · intro i hi1 hi2
    have hclen : cur.length = xs.length + 1 := shiftList_length xs j pad hj_le
    have hget_jm1 : cur.getD (j - 1) 0 = xs[j - 1]'(by wr_omega) := by
      rw [List.getD_eq_getElem _ 0 (by wr_omega)]
      simp only [cur, shiftList, List.append_assoc]
      rw [List.getElem_append_left (by simp [List.length_take]; wr_omega), List.getElem_take]
    rw [List.getElem_set]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, shiftList, List.append_assoc, hget_jm1]
      rw [List.getElem_append_right (by simp [List.length_take])]
      have hsub1 : j - (xs.take (j - 1)).length = 1 := by simp [List.length_take]; wr_omega
      simp only [List.cons_append, List.nil_append, hsub1, List.getElem_cons_succ, List.getElem_drop,
        Nat.add_zero]
    · simp only [hij, ↓reduceIte, cur, shiftList, List.append_assoc]
      by_cases hlt : i < j - 1
      · rw [List.getElem_append_left (by simp [List.length_take]; wr_omega), List.getElem_take,
          List.getElem_append_left (by simp [List.length_take]; wr_omega), List.getElem_take]
      · by_cases heq : i = j - 1
        · subst heq
          rw [List.getElem_append_left (by simp [List.length_take]; wr_omega), List.getElem_take,
            List.getElem_append_right (by simp [List.length_take])]
          simp [List.length_take, Nat.min_eq_left (show j - 1 ≤ xs.length by wr_omega)]
        · have hgt : j < i := by wr_omega
          have hi_lt : i < xs.length + 1 := by
            rw [List.length_set, hclen] at hi1; exact hi1
          have ht1 : (xs.take j).length = j := by simp [List.length_take]; wr_omega
          have ht2 : (xs.take (j - 1)).length = j - 1 := by simp [List.length_take]; wr_omega
          rw [List.getElem_append_right (by rw [ht1]; wr_omega),
            List.getElem_append_right (by rw [ht1]; simp; wr_omega),
            List.getElem_append_right (by rw [ht2]; wr_omega),
            List.getElem_append_right (by rw [ht2]; simp; wr_omega),
            List.getElem_drop, List.getElem_drop]
          congr 1; simp [ht1, ht2]; wr_omega

private irreducible_def SortInsScanInv (xs : List ℕ) (v pos done : ℕ) : Prop :=
  pos ≤ sortedInsPos xs v ∧ (done = 0 ∨ (done = 1 ∧ pos = sortedInsPos xs v))

private irreducible_def SortInsShiftInv (xs : List ℕ) (pos j : ℕ) (cur : List ℕ) : Prop :=
  pos ≤ j ∧ j ≤ xs.length ∧ ∃ pad, cur = shiftList xs j pad

set_option maxHeartbeats 800000 in
theorem tdSortInsertDedup_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdSortInsertDedup) :
    Meets ws prog f ((tdSortInsertDedupSpec ws).withCost fun (xs, _, _) _ => 110 * xs.length + 140) := by
  sep_enter ⟨xs, B0, v⟩ with hpw hres_le hxs_B0 hpR_ws hws hv_ws
  sep_words
  wr_set posT := sortedInsPos xs v
  have hposT_le : posT ≤ xs.length := sortedInsPos_le_length xs v
  have hposT_lt := (sortedInsPos_lt_spec (xs := xs) (v := v)).1
  have hposT_ge := (sortedInsPos_lt_spec (xs := xs) (v := v)).2
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpR_end : 0 < B0 → pRow + B0 ≤ 2 ^ ws := fun _ => by wr_omega
  sep_step -- pos := 0
  sep_step -- done := 0
  -- Phase 1: scan for insertion position `posT`
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pRow, xs.length, v, st.1, st.2.1, st.2.2, 0, 0],
      SortInsScanInv xs v st.1 st.2.1,
      50 * (posT - st.1 + (1 - st.2.1)) + 50 * xs.length + 60,
      [Assn.list pRow xs, Assn.block (pRow + xs.length) (B0 - xs.length)]⟩ : SInv))
    (fun st => posT - st.1 + (1 - st.2.1))
    from (0, 0, 0)
    with ⟨pos, done, x0⟩
  · rw [SortInsScanInv_def] at hinv
    rcases hinv with ⟨hpos_le, hdone⟩
    have hd0 : done = 0 := hcond
    subst hd0
    sep_step -- if pos < curLen
    · have hpos_lt_len : pos < xs.length := hcond_1
      have hpR_pos : pRow + pos < 2 ^ ws := by wr_omega
      have hget : xs[pos]'hpos_lt_len = xs.getD pos 0 := (List.getD_eq_getElem _ 0 hpos_lt_len).symm
      sep_step -- x := mem[pRow + pos]
      sep_step -- if x < v
      · have hlt_v : xs.getD pos 0 < v := by rw [← hget]; wr_omega
        have hpos_lt_T : pos < posT := by
          by_contra hge
          have heq : pos = posT := by wr_omega
          have h2 := hposT_ge (by wr_omega); dsimp only [posT] at heq; rw [← heq] at h2; wr_omega
        sep_step -- pos := pos + 1
        rw [SortInsScanInv_def]; exact ⟨by wr_omega, Or.inl rfl⟩
      · have hge_v : v ≤ xs.getD pos 0 := by rw [← hget]; wr_omega
        have hpos_eq_T : pos = posT := by
          by_contra hne
          have := hposT_lt pos (by wr_omega); wr_omega
        sep_step -- done := 1
        rw [SortInsScanInv_def]; exact ⟨by wr_omega, Or.inr ⟨rfl, hpos_eq_T⟩⟩
    · have hpos_eq_T : pos = posT := by wr_omega
      sep_step -- done := 1
      rw [SortInsScanInv_def]; exact ⟨by wr_omega, Or.inr ⟨rfl, hpos_eq_T⟩⟩
  · rw [SortInsScanInv_def] at hinv
    rcases hinv with ⟨hpos_le, hdone⟩
    have hpos_eq_T : pos = posT := by
      rcases hdone with rfl | ⟨_, heq⟩
      · wr_omega
      · exact heq
    subst hpos_eq_T
    have hres_eq := insertSortedDedup_eq_take_drop hpw v
    dsimp only at hres_eq
    sep_step -- if pos < curLen
    · have hpos_lt : posT < xs.length := hcond_1
      have hpR_pos : pRow + posT < 2 ^ ws := by wr_omega
      have hget : xs[posT]'hpos_lt = xs.getD posT 0 := (List.getD_eq_getElem _ 0 hpos_lt).symm
      sep_step -- seq_assoc
      sep_step -- x := mem[pRow + pos]
      sep_step -- if x == v
      · have heq_v : xs.getD posT 0 = v := by rw [← hget]; exact hcond_2
        have hdup : insertSortedDedup xs v = xs := by
          rw [hres_eq]; dsimp only [posT] at hpos_lt heq_v; rw [if_pos ⟨hpos_lt, heq_v⟩]
        rw [hdup]
        sep_step -- return curLen ;; ...
      · have hne_v : xs.getD posT 0 ≠ v := by rw [← hget]; exact hcond_2
        have hins : insertSortedDedup xs v = xs.take posT ++ [v] ++ xs.drop posT := by
          rw [hres_eq]; dsimp only [posT] at hne_v ⊢; rw [if_neg (fun h => hne_v h.2)]
        have hins_len : (insertSortedDedup xs v).length = xs.length + 1 := by
          rw [hins]; simp [List.length_take, List.length_drop, Nat.min_eq_left hposT_le]; wr_omega
        have hroom : xs.length < B0 := by wr_omega
        sep_step -- skip (inner if)
        -- Phase 2: shift `xs[posT..xs.length)` right by 1 and write `v` at `posT`
        sep_apply (block_pop_one_db (pRow + xs.length) (B0 - xs.length) (by wr_omega))
        sep_apply (show Assn.list pRow xs * Assn.list (pRow + xs.length) [v_1] =
            Assn.list pRow (shiftList xs xs.length v_1) by
          unfold shiftList; simp [Assn.list_append])
        sep_step -- j := curLen
        sep_while (fun st : ℕ × List ℕ × ℕ =>
          (⟨[pRow, xs.length, v, posT, done, xs[posT]'hpos_lt, st.1, st.2.2],
            SortInsShiftInv xs posT st.1 st.2.1,
            50 * (st.1 - posT) + 20,
            [Assn.list pRow st.2.1, Assn.block (pRow + xs.length + 1) (B0 - xs.length - 1)]⟩ : SInv))
          (fun st => st.1 - posT)
          from (xs.length, shiftList xs xs.length v_1, 0)
          with ⟨j, cur, prev0⟩
        · rw [SortInsShiftInv_def] at hinv
          rcases hinv with ⟨hj_ge, hj_le, pad, rfl⟩
          have hj_pos : 0 < j := by wr_omega
          have hclen := shiftList_length xs j pad hj_le
          have hpR_jm1 : pRow + (j - 1) < 2 ^ ws := by have := hpR_end (by wr_omega); wr_omega
          have hpR_j : pRow + j < 2 ^ ws := by have := hpR_end (by wr_omega); wr_omega
          sep_step -- prev := mem[pRow + (j - 1)]
          subst hprev
          sep_step -- mem[pRow + j] := prev
          have hstep_eq := shiftList_set_step (xs := xs) (pad := pad) hj_pos hj_le
          have hget_jm : (shiftList xs j pad)[j - 1]'(by wr_omega) = (shiftList xs j pad).getD (j - 1) 0 :=
            (List.getD_eq_getElem _ 0 (by wr_omega)).symm
          rw [hget_jm]
          sep_apply (show Assn.list pRow ((shiftList xs j pad).set j ((shiftList xs j pad).getD (j - 1) 0)) =
              Assn.list pRow (shiftList xs (j - 1) (xs[j - 1]'(by wr_omega))) by rw [hstep_eq])
          sep_step -- j := j - 1
          rw [SortInsShiftInv_def]; exact ⟨by wr_omega, by wr_omega, xs[j - 1]'(by wr_omega), rfl⟩
        · rw [SortInsShiftInv_def] at hinv
          rcases hinv with ⟨hj_ge, hj_le, pad, rfl⟩
          have hj_eq : j = posT := by wr_omega
          subst hj_eq
          have hclen := shiftList_length xs posT pad hj_le
          sep_step -- mem[pRow + pos] := v
          have hfinal : (shiftList xs posT pad).set posT v = insertSortedDedup xs v := by
            rw [hins]; apply List.ext_getElem
            · rw [List.length_set, hclen]; simp [List.length_take, List.length_drop, Nat.min_eq_left hposT_le]; wr_omega
            · intro i hi1 hi2
              rw [List.getElem_set]
              by_cases hip : posT = i
              · subst hip; simp [List.append_assoc, List.getElem_append_right, List.length_take, Nat.min_eq_left hposT_le]
              · simp only [hip, ↓reduceIte, shiftList, List.append_assoc]
                by_cases hlt : i < posT
                · rw [List.getElem_append_left (by simp [List.length_take]; wr_omega),
                    List.getElem_append_left (by simp [List.length_take]; wr_omega)]
                · have ht : (xs.take posT).length = posT := by simp; wr_omega
                  rw [List.getElem_append_right (by rw [ht]; wr_omega),
                    List.getElem_append_right (by rw [ht]; simp; wr_omega),
                    List.getElem_append_right (by rw [ht]; wr_omega),
                    List.getElem_append_right (by rw [ht]; simp; wr_omega)]
                  congr 1
          sep_apply (show Assn.list pRow ((shiftList xs posT pad).set posT v) =
              Assn.list pRow (insertSortedDedup xs v) by rw [hfinal])
          sep_apply (show Assn.block (pRow + xs.length + 1) (B0 - xs.length - 1) =
              Assn.block (pRow + (insertSortedDedup xs v).length) (B0 - (insertSortedDedup xs v).length) by
            rw [hins_len]; congr 1 <;> wr_omega)
          sep_step -- return curLen + 1
    · have hpos_eq : posT = xs.length := by wr_omega
      have hins : insertSortedDedup xs v = xs ++ [v] := by
        rw [hres_eq]
        have hsp : sortedInsPos xs v = xs.length := hpos_eq
        simp [hsp]
      have hins_len : (insertSortedDedup xs v).length = xs.length + 1 := by rw [hins]; simp
      have hroom : xs.length < B0 := by wr_omega
      have hpR_pos : pRow + posT < 2 ^ ws := by wr_omega
      sep_step -- skip (outer if)
      sep_apply (block_pop_one_db (pRow + xs.length) (B0 - xs.length) (by wr_omega))
      sep_step -- j := curLen
      sep_while (fun st : ℕ =>
        (⟨[pRow, xs.length, v, posT, done, x0, st, 0],
          st = posT, 15,
          [Assn.list pRow xs, Assn.list (pRow + xs.length) [v_1],
           Assn.block (pRow + xs.length + 1) (B0 - xs.length - 1)]⟩ : SInv))
        (fun _ => 0)
        from xs.length with j
      · sep_apply (show Assn.list (pRow + xs.length) [v_1] = Assn.list (pRow + posT) [v_1] by rw [hpos_eq])
        sep_step -- mem[pRow + pos] := v
        sep_apply (show Assn.list pRow xs * Assn.list (pRow + posT) ([v_1].set 0 v) =
            Assn.list pRow (insertSortedDedup xs v) by
          rw [hpos_eq, hins, Assn.list_append]; rfl)
        sep_apply (show Assn.block (pRow + xs.length + 1) (B0 - xs.length - 1) =
            Assn.block (pRow + (insertSortedDedup xs v).length) (B0 - (insertSortedDedup xs v).length) by
          rw [hins_len]; congr 1 <;> wr_omega)
        sep_step -- return curLen + 1

/-- Decodes one encoded bag `encList raw` at `pEnc` into sorted deduplicated `pRow[0..B0)` and
writes its cardinality to `pBLCell`, returning `pEnc + 1 + raw.length`. -/
wram_def tdDecodeOneBag (insP fillP : ℕ) (pEnc, pRow, pBLCell, B0) {
  rawLen := mem[pEnc]
  curLen := 0
  j := 0
  while j < rawLen {
    v := mem[pEnc + 1 + j]
    curLen := insP(pRow, curLen, v)
    j := j + 1
  }
  rem := B0 - curLen
  _r := fillP(pRow + curLen, rem, 0)
  mem[pBLCell] := curLen
  return pEnc + 1 + rawLen
}

structure DecodeOneBagIn where
  raw : List ℕ
  B0 : ℕ

def tdDecodeOneBagSpec (ws : ℕ) : Spec DecodeOneBagIn where
  pre := fun d args =>
    ⨆ (pEnc : ℕ) (pRow : ℕ) (pBLCell : ℕ) (oldBL : ℕ),
      ⌜args = [pEnc, pRow, pBLCell, d.B0] ∧
        d.raw.toFinset.card ≤ d.B0 ∧
        pEnc + 1 + d.raw.length < 2 ^ ws ∧ pRow + d.B0 < 2 ^ ws ∧ d.B0 + d.raw.length + 32 < 2 ^ ws⌝ *
      Assn.list pEnc (encList d.raw) * Assn.block pRow d.B0 * (pBLCell ↦ oldBL)
  post := fun d args nxtEnc =>
    ⨆ (pEnc : ℕ) (pRow : ℕ) (pBLCell : ℕ),
      ⌜args = [pEnc, pRow, pBLCell, d.B0] ∧ nxtEnc = pEnc + 1 + d.raw.length⌝ *
      Assn.list pEnc (encList d.raw) * Assn.list pRow (encodeBagRow d.B0 d.raw.toFinset) *
      (pBLCell ↦ d.raw.toFinset.card)

private irreducible_def DecodeOneBagInv (raw : List ℕ) (j : ℕ) (cur : List ℕ) : Prop :=
  j ≤ raw.length ∧ cur = (raw.take j).foldl insertSortedDedup [] ∧ cur.Pairwise (· < ·)

set_option maxHeartbeats 800000 in
theorem tdDecodeOneBag_meets {ws : ℕ} {prog : Program} {f insP fillP : ℕ} {Kfill : ℕ}
    (hp : prog.procs[f]? = some (tdDecodeOneBag insP fillP))
    (hins : Meets ws prog insP ((tdSortInsertDedupSpec ws).withCost fun (xs, _, _) _ => 110 * xs.length + 140))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1))) :
    Meets ws prog f ((tdDecodeOneBagSpec ws).withCost fun d _ =>
      d.raw.length * (110 * d.B0 + 190) + Kfill * (d.B0 + 1) + 80) := by
  sep_enter d with hcard_B0 hpEnc_ws hpRow_ws hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpw_take : ∀ j, ((d.raw.take j).foldl insertSortedDedup []).Pairwise (· < ·) := by
    intro j
    have heq := insertSortedDedup_eq_sort (d.raw.take j)
    rw [heq]
    exact ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hlen_take : ∀ j, ((d.raw.take j).foldl insertSortedDedup []).length ≤ d.B0 := by
    intro j
    rw [insertSortedDedup_eq_sort, Finset.length_sort]
    exact le_trans (Finset.card_le_card fun x hx => by
      rw [List.mem_toFinset] at hx ⊢; exact List.mem_of_mem_take hx) hcard_B0
  wr_set stepC := 110 * d.B0 + 190 with hsc_def
  have henc_len : (encList d.raw).length = d.raw.length + 1 := by simp [encList]
  have henc_0 : (encList d.raw)[0]'(by wr_omega) = d.raw.length := rfl
  sep_step -- rawLen := mem[pEnc]
  subst hrawLen; rw [henc_0]
  sep_step -- curLen := 0
  sep_step -- j := 0
  sep_apply (show Assn.block pRow d.B0 = Assn.list pRow [] * Assn.block (pRow + ([] : List ℕ).length) (d.B0 - ([] : List ℕ).length) by simp)
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pEnc, pRow, pBLCell, d.B0, d.raw.length, st.2.1.length, st.1, st.2.2, 0, 0],
      DecodeOneBagInv d.raw st.1 st.2.1,
      (d.raw.length - st.1) * stepC + Kfill * (d.B0 + 1) + 45,
      [Assn.list pEnc (encList d.raw), Assn.list pRow st.2.1,
       Assn.block (pRow + st.2.1.length) (d.B0 - st.2.1.length), (pBLCell ↦ oldBL)]⟩ : SInv))
    (fun st => d.raw.length - st.1)
    from (0, [], 0)
    with ⟨j, cur, v0⟩
  · rw [DecodeOneBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hcur, hpw⟩
    have hj_lt : j < d.raw.length := by wr_omega
    have hcur_le : cur.length ≤ d.B0 := by rw [hcur]; exact hlen_take j
    have hnxt_eq : insertSortedDedup cur (d.raw[j]'hj_lt) =
        (d.raw.take (j + 1)).foldl insertSortedDedup [] := by
      rw [hcur, List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hnxt_le : (insertSortedDedup cur (d.raw[j]'hj_lt)).length ≤ d.B0 := by
      rw [hnxt_eq]; exact hlen_take (j + 1)
    have hv_ws : d.raw[j]'hj_lt < 2 ^ ws := hwords_1 _ (by simp [encList])
    have hpE_1j : pEnc + 1 + j < 2 ^ ws := by wr_omega
    have hget_enc : (encList d.raw)[j + 1]'(by simp [encList]; exact hj_lt) = d.raw[j]'hj_lt := by
      simp [encList]
    have hsplit : ((d.raw.length : ℤ) - (j : ℤ)) * (stepC : ℤ) =
        ((d.raw.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- v := mem[pEnc + 1 + j]
    subst hv; rw [hget_enc]
    sep_step from (cur, d.B0, d.raw[j]'hj_lt)
    sep_step -- j := j + 1
    rw [DecodeOneBagInv_def]
    exact ⟨by wr_omega, hnxt_eq, pairwise_insertSortedDedup hpw _⟩
  · rw [DecodeOneBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hcur, _⟩
    have hj_eq : j = d.raw.length := by wr_omega
    subst hj_eq
    have hcur_sort : cur = d.raw.toFinset.sort (· ≤ ·) := by
      rw [hcur, List.take_length, insertSortedDedup_eq_sort]
    subst hcur_sort
    have hslen : (d.raw.toFinset.sort (· ≤ ·)).length = d.raw.toFinset.card := Finset.length_sort _
    sep_step -- rem := B0 - curLen
    sep_apply (show Assn.block (pRow + (d.raw.toFinset.sort (· ≤ ·)).length)
          (d.B0 - (d.raw.toFinset.sort (· ≤ ·)).length) =
        ⨆ tailL : List ℕ, ⌜tailL.length = d.B0 - (d.raw.toFinset.sort (· ≤ ·)).length⌝ *
          Assn.list (pRow + (d.raw.toFinset.sort (· ≤ ·)).length) tailL from rfl)
    have hfill_cost : Kfill * (tailL.length + 1) ≤ Kfill * (d.B0 + 1) :=
      Nat.mul_le_mul_left Kfill (by wr_omega)
    sep_step from (tailL, 0)
    sep_apply (show Assn.list pRow (d.raw.toFinset.sort (· ≤ ·)) *
        Assn.list (pRow + (d.raw.toFinset.sort (· ≤ ·)).length)
          (List.replicate tailL.length 0) =
        Assn.list pRow (encodeBagRow d.B0 d.raw.toFinset) by
      unfold encodeBagRow; rw [Assn.list_append, h, hslen])
    sep_step -- mem[pBLCell] := curLen
    rw [hslen]
    sep_step -- return pEnc + 1 + rawLen
    have hfcZ : ((Kfill * (tailL.length + 1) : ℕ) : ℤ) ≤ ((Kfill * (d.B0 + 1) : ℕ) : ℤ) := by
      exact_mod_cast hfill_cost
    push_cast at hfcZ ⊢; wr_linarith

/-- Decodes `encLists D.bags` at `pEnc` into `pTopBL[0..K)` and `pTopBag[0..K * B0)`, returning
the pointer to `encPairs D.treeEdges` (`pEnc + (encLists D.bags).length`). -/
wram_def tdDecodeBags (oneBagP : ℕ) (pEnc, pTopBL, pTopBag, B0) {
  K := mem[pEnc]
  cur := pEnc + 1
  t := 0
  while t < K {
    cur := oneBagP(cur, pTopBag + t * B0, pTopBL + t, B0)
    t := t + 1
  }
  return cur
}

structure DecodeBagsIn where
  bags : List (List ℕ)
  B0 : ℕ

def tdDecodeBagsSpec (ws : ℕ) : Spec DecodeBagsIn where
  pre := fun d args =>
    ⨆ (pEnc : ℕ) (pTopBL : ℕ) (pTopBag : ℕ),
      ⌜args = [pEnc, pTopBL, pTopBag, d.B0] ∧
        (∀ b ∈ d.bags, b.toFinset.card ≤ d.B0) ∧
        pEnc + (encLists d.bags).length + 16 < 2 ^ ws ∧
        pTopBL + d.bags.length < 2 ^ ws ∧
        pTopBag + d.bags.length * d.B0 < 2 ^ ws ∧
        d.bags.length * d.B0 + (encLists d.bags).length + d.B0 + 64 < 2 ^ ws⌝ *
      Assn.list pEnc (encLists d.bags) *
      Assn.block pTopBL d.bags.length *
      Assn.block pTopBag (d.bags.length * d.B0)
  post := fun d args pEdgesEnc =>
    ⨆ (pEnc : ℕ) (pTopBL : ℕ) (pTopBag : ℕ),
      ⌜args = [pEnc, pTopBL, pTopBag, d.B0] ∧ pEdgesEnc = pEnc + (encLists d.bags).length⌝ *
      Assn.list pEnc (encLists d.bags) *
      Assn.list pTopBL (d.bags.map fun b => b.toFinset.card) *
      Assn.list pTopBag (d.bags.flatMap fun b => encodeBagRow d.B0 b.toFinset)

set_option maxHeartbeats 800000 in
theorem tdDecodeBags_meets {ws : ℕ} {prog : Program} {f oneBagP : ℕ} {Kfill : ℕ}
    (hp : prog.procs[f]? = some (tdDecodeBags oneBagP))
    (hone : Meets ws prog oneBagP ((tdDecodeOneBagSpec ws).withCost fun d _ =>
      d.raw.length * (110 * d.B0 + 190) + Kfill * (d.B0 + 1) + 80)) :
    Meets ws prog f ((tdDecodeBagsSpec ws).withCost fun d _ =>
      (encLists d.bags).length * (110 * d.B0 + Kfill * (d.B0 + 1) + 280) + 60) := by
  sep_enter d with hcards hpEnc_ws hpBL_ws hpBag_ws hws
  sep_words
  wr_set cStep := 110 * d.B0 + Kfill * (d.B0 + 1) + 280 with hcs_def
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpBL_end : 0 < d.bags.length → pTopBL + d.bags.length ≤ 2 ^ ws := fun _ => by wr_omega
  have hpBag_end : 0 < d.bags.length * d.B0 → pTopBag + d.bags.length * d.B0 ≤ 2 ^ ws := fun _ => by wr_omega
  have henc_len : 0 < (encLists d.bags).length := by simp [encLists]
  have henc_0 : (encLists d.bags)[0]'henc_len = d.bags.length := rfl
  sep_step -- K := mem[pEnc]
  subst hK; rw [henc_0]
  sep_step -- cur := pEnc + 1
  sep_step -- t := 0
  sep_apply (show Assn.list pEnc (encLists d.bags) =
      Assn.list pEnc (encBagsPrefix d.bags 0) * Assn.list (pEnc + (encBagsPrefix d.bags 0).length) (encBagsSuffix d.bags 0) by
    conv_lhs => rw [encLists_split_at d.bags 0]
    exact Assn.list_append _ _ _)
  sep_apply (show Assn.block pTopBL d.bags.length =
      Assn.list pTopBL ((d.bags.take 0).map fun b => b.toFinset.card) *
      Assn.block (pTopBL + 0) (d.bags.length - 0) by simp)
  sep_apply (show Assn.block pTopBag (d.bags.length * d.B0) =
      Assn.list pTopBag ((d.bags.take 0).flatMap fun b => encodeBagRow d.B0 b.toFinset) *
      Assn.block (pTopBag + 0 * d.B0) ((d.bags.length - 0) * d.B0) by simp)
  sep_while (fun t : ℕ =>
    (⟨[pEnc, pTopBL, pTopBag, d.B0, d.bags.length, pEnc + (encBagsPrefix d.bags t).length, t],
      t ≤ d.bags.length,
      (encBagsSuffix d.bags t).length * cStep + 15,
      [Assn.list pEnc (encBagsPrefix d.bags t),
       Assn.list (pEnc + (encBagsPrefix d.bags t).length) (encBagsSuffix d.bags t),
       Assn.list pTopBL ((d.bags.take t).map fun b => b.toFinset.card),
       Assn.block (pTopBL + t) (d.bags.length - t),
       Assn.list pTopBag ((d.bags.take t).flatMap fun b => encodeBagRow d.B0 b.toFinset),
       Assn.block (pTopBag + t * d.B0) ((d.bags.length - t) * d.B0)]⟩ : SInv))
    (fun t => d.bags.length - t)
    from 0 with t
  · have ht_lt : t < d.bags.length := hcond
    wr_set b := d.bags[t]'ht_lt
    have hb_card : b.toFinset.card ≤ d.B0 := hcards b (List.getElem_mem ht_lt)
    have hsuf_eq : encBagsSuffix d.bags t = encList b ++ encBagsSuffix d.bags (t + 1) :=
      encBagsSuffix_cons ht_lt
    have hpref_next : encBagsPrefix d.bags (t + 1) = encBagsPrefix d.bags t ++ encList b := by
      unfold encBagsPrefix
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
    have helen : (encList b).length = 1 + b.length := by simp [encList]; wr_omega
    have htot_len : (encBagsPrefix d.bags t).length + (encBagsSuffix d.bags t).length = (encLists d.bags).length := by
      rw [← List.length_append, ← encLists_split_at]
    have hsuf_len : (encBagsSuffix d.bags t).length = (1 + b.length) + (encBagsSuffix d.bags (t + 1)).length := by
      rw [hsuf_eq, List.length_append, helen]
    have hpCur_ws : pEnc + (encBagsPrefix d.bags t).length + 1 + b.length < 2 ^ ws := by wr_omega
    have hws_one : d.B0 + b.length + 32 < 2 ^ ws := by wr_omega
    have htB_ws : t * d.B0 < 2 ^ ws := by
      have : t * d.B0 ≤ d.bags.length * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega); wr_omega
    have hpBag_t : pTopBag + t * d.B0 + d.B0 < 2 ^ ws := by
      have h1 : (t + 1) * d.B0 ≤ d.bags.length * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega)
      have h2 : t * d.B0 + d.B0 = (t + 1) * d.B0 := by ring
      wr_omega
    have hpBag_t0 : pTopBag + t * d.B0 < 2 ^ ws := by wr_omega
    have hpBL_t : pTopBL + t < 2 ^ ws := by wr_omega
    sep_apply (show Assn.list (pEnc + (encBagsPrefix d.bags t).length) (encBagsSuffix d.bags t) =
        Assn.list (pEnc + (encBagsPrefix d.bags t).length) (encList b) *
        Assn.list (pEnc + (encBagsPrefix d.bags t).length + (1 + b.length)) (encBagsSuffix d.bags (t + 1)) by
      rw [hsuf_eq, Assn.list_append, helen])
    sep_apply (block_pop_one_db (pTopBL + t) (d.bags.length - t) (by wr_omega))
    sep_apply (show Assn.block (pTopBag + t * d.B0) ((d.bags.length - t) * d.B0) =
        Assn.block (pTopBag + t * d.B0) d.B0 *
        Assn.block (pTopBag + (t + 1) * d.B0) ((d.bags.length - (t + 1)) * d.B0) by
      have h1 : (d.bags.length - t) * d.B0 = d.B0 + (d.bags.length - (t + 1)) * d.B0 := by
        have : d.bags.length - t = 1 + (d.bags.length - (t + 1)) := by wr_omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h2 : pTopBag + t * d.B0 + d.B0 = pTopBag + (t + 1) * d.B0 := by ring
      rw [h1, Assn.block_add, h2])
    sep_apply (show Assn.list (pTopBL + t) [v] = (pTopBL + t ↦ v) by simp [Assn.list])
    sep_step from (DecodeOneBagIn.mk b d.B0)
    -- Reassemble prefix/suffix & decoded lists
    sep_apply (show Assn.list pEnc (encBagsPrefix d.bags t) *
        Assn.list (pEnc + (encBagsPrefix d.bags t).length) (encList b) =
        Assn.list pEnc (encBagsPrefix d.bags (t + 1)) by
      rw [hpref_next, Assn.list_append])
    sep_apply (show Assn.list (pEnc + (encBagsPrefix d.bags t).length + (1 + b.length)) (encBagsSuffix d.bags (t + 1)) =
        Assn.list (pEnc + (encBagsPrefix d.bags (t + 1)).length) (encBagsSuffix d.bags (t + 1)) by
      rw [hpref_next, List.length_append, helen, Nat.add_assoc])
    sep_apply (show Assn.list pTopBL ((d.bags.take t).map fun x => x.toFinset.card) *
        (pTopBL + t ↦ b.toFinset.card) =
        Assn.list pTopBL ((d.bags.take (t + 1)).map fun x => x.toFinset.card) by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some, List.map_append,
        Assn.list_append, List.length_map, List.length_take, Nat.min_eq_left (by wr_omega)]
      simp [b, Assn.list])
    sep_apply (show Assn.block (pTopBL + t + 1) (d.bags.length - t - 1) =
        Assn.block (pTopBL + (t + 1)) (d.bags.length - (t + 1)) by congr 1 <;> wr_omega)
    sep_apply (show Assn.list pTopBag ((d.bags.take t).flatMap fun x => encodeBagRow d.B0 x.toFinset) *
        Assn.list (pTopBag + t * d.B0) (encodeBagRow d.B0 b.toFinset) =
        Assn.list pTopBag ((d.bags.take (t + 1)).flatMap fun x => encodeBagRow d.B0 x.toFinset) by
      have hfl_len : ((d.bags.take t).flatMap fun x => encodeBagRow d.B0 x.toFinset).length = t * d.B0 := by
        rw [List.length_flatMap]
        have hmap : ((d.bags.take t).map fun x => (encodeBagRow d.B0 x.toFinset).length) =
            List.replicate t d.B0 := by
          apply List.ext_getElem
          · simp; wr_omega
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
            have hi_lt : i < d.bags.length := by simp at hi2; wr_omega
            exact encodeBagRow_length (hcards _ (List.getElem_mem hi_lt))
        rw [hmap, List.sum_replicate, smul_eq_mul]
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Assn.list_append, hfl_len])
    have hcur_next : pEnc + (encBagsPrefix d.bags t).length + 1 + b.length =
        pEnc + (encBagsPrefix d.bags (t + 1)).length := by
      rw [hpref_next, List.length_append, helen]; wr_omega
    sep_step -- t := t + 1
    · have hcost_b : b.length * (110 * d.B0 + 190) + Kfill * (d.B0 + 1) + 80 + 40 ≤
          (1 + b.length) * cStep := by
        have h1 : b.length * (110 * d.B0 + 190) ≤ b.length * cStep :=
          Nat.mul_le_mul_left b.length (by rw [hcs_def]; wr_omega)
        have h2 : Kfill * (d.B0 + 1) + 120 ≤ cStep := by rw [hcs_def]; wr_omega
        have h3 : (1 + b.length) * cStep = cStep + b.length * cStep := by ring
        wr_omega
      have hsplit : ((encBagsSuffix d.bags t).length : ℤ) * (cStep : ℤ) =
          (((1 + b.length) * cStep : ℕ) : ℤ) + ((encBagsSuffix d.bags (t + 1)).length : ℤ) * (cStep : ℤ) := by
        rw [hsuf_len]; push_cast; ring
      have hcZ : ((b.length * (110 * d.B0 + 190) + Kfill * (d.B0 + 1) + 80 + 40 : ℕ) : ℤ) ≤
          (((1 + b.length) * cStep : ℕ) : ℤ) := by exact_mod_cast hcost_b
      rw [hsplit]; push_cast at hcZ ⊢; wr_linarith
  · have ht_eq : t = d.bags.length := by wr_omega
    subst ht_eq
    sep_apply (show Assn.list pEnc (encBagsPrefix d.bags d.bags.length) *
        Assn.list (pEnc + (encBagsPrefix d.bags d.bags.length).length) (encBagsSuffix d.bags d.bags.length) =
        Assn.list pEnc (encLists d.bags) by
      rw [← Assn.list_append, ← encLists_split_at])
    sep_apply (show Assn.block (pTopBL + d.bags.length) (d.bags.length - d.bags.length) = 1 by
      rw [Nat.sub_self]; exact Assn.block_zero _)
    sep_apply (show Assn.block (pTopBag + d.bags.length * d.B0) ((d.bags.length - d.bags.length) * d.B0) = 1 by
      rw [Nat.sub_self, Nat.zero_mul]; exact Assn.block_zero _)
    have hpref_full : (encBagsPrefix d.bags d.bags.length).length = (encLists d.bags).length := by
      simp [encBagsPrefix, encLists]
    rw [List.take_length, hpref_full]
    sep_step -- return cur
  · have hsuf0 : (encBagsSuffix d.bags 0).length ≤ (encLists d.bags).length := by
      simp [encBagsSuffix, encLists]
    have hm := Nat.mul_le_mul_right cStep hsuf0
    have hmZ : (((encBagsSuffix d.bags 0).length * cStep : ℕ) : ℤ) ≤
        (((encLists d.bags).length * cStep : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast at hmZ ⊢; wr_linarith

/-- Deterministic Word-RAM module for decoding `encLists D.bags` (`tdDecodeBags`). -/
def tdDecodeBagsMod : Module String :=
  ⟨[
    ("tdSortInsertDedup", fun _ => tdSortInsertDedup),
    ("tdDecodeOneBag", fun i => tdDecodeOneBag (i "tdSortInsertDedup") (i "fill")),
    ("tdDecodeBags", fun i => tdDecodeBags (i "tdDecodeOneBag"))
  ]⟩

theorem tdDecodeBagsMod_noRand : tdDecodeBagsMod.NoRand := by
  wram_no_rand

end WramDecodeBags

end MinorDecomp.Dyn
