module

public import MinorDecomp.Dyn.WramWitnessLocal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Local Witness Automaton Encoding Builders, Part 2

Implements and verifies the remaining local encoding builders used inside `witEval`:
* `witRestrictEncode`: computes `hornerEncodeLocalCol ℓ (restrictLocalCol ℓ Y colMap)` in
  `O(B^2 + 1)` time;
* `witBagCode`: computes `packTernary (bagStateLocal ℓ B X colMap)` (`= (codeBag ...).1`) in
  `O(B + 1)` time;
* `witFillBorn`: fills `pBornVerts` (`(B \ X).sort (· ≤ ·)`) and the vertex-code prefix of `pCodes`
  in `O(B + 1)` time;
* `witFillEdges`: appends the edge-code suffix of `pCodes` (handling both `arity = 0` leaf edges
  `graphEdgesFinset (leafBG HB X)` and `arity ≥ 1` internal edges `HB.edges`) in `O(B^2 + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Pure Helpers for Restriction, Ternary Packing, and Attachment Lists -/

section Local2Helpers

private lemma block_one_pts_wl2 (p : ℕ) : Assn.block p 1 = ⨆ v : ℕ, (p ↦ v) := by
  simp only [Assn.block]; apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => (p ↦ v')) v
    · simp [hl, Assn.pure_false_mul]
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

lemma restrictLocalCol_digits_getElem {ℓ : ℕ} {B_bag Y : Finset ℕ} {colMap : ℕ → Fin (ℓ + 1)}
    (hYB : Y ⊆ B_bag) {j : ℕ} (hj : j < ℓ + 1) :
    (localColDigits ℓ (restrictLocalCol ℓ Y colMap))[j]'(by rw [localColDigits_length]; exact hj) =
      if h : j < Y.card then
        let v := (Y.sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact h)
        let pos := natIdxOf v (B_bag.sort (· ≤ ·))
        ((B_bag.sort (· ≤ ·)).map fun u => (colMap u).1)[pos]'(by
          rw [List.length_map]
          exact natIdxOf_lt ((Finset.mem_sort _).mpr (hYB ((Finset.mem_sort _).mp (List.getElem_mem _)))))
      else 0 := by
  simp only [localColDigits, List.getElem_map, List.getElem_finRange, restrictLocalCol, Fin.val_cast]
  have hYlen : (Y.sort (· ≤ ·)).length = Y.card := Finset.length_sort _
  by_cases h : j < Y.card
  · have hj' : j < (Y.sort (· ≤ ·)).length := by wr_omega
    simp only [h, hj', ↓reduceDIte]
    have hvY : (Y.sort (· ≤ ·))[j]'hj' ∈ Y := (Finset.mem_sort _).mp (List.getElem_mem hj')
    have hvbs : (Y.sort (· ≤ ·))[j]'hj' ∈ B_bag.sort (· ≤ ·) := (Finset.mem_sort _).mpr (hYB hvY)
    simp only [List.getElem_map, getElem_natIdxOf hvbs]
  · have hj' : ¬ j < (Y.sort (· ≤ ·)).length := by wr_omega
    simp only [h, hj', ↓reduceDIte]

/-- Suffix ternary packing `∑_{i=k}^{n-1} f(i) * 3^(i - k)` for `k ≤ n`. -/
def tailPackTernary : {n : ℕ} → (Fin n → Fin 3) → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, f, k =>
    if hk : k < n + 1 then (f ⟨k, hk⟩).1 + 3 * tailPackTernary (n := n + 1) f (k + 1)
    else 0
termination_by n _ k => n - k

lemma tailPackTernary_ge {n : ℕ} (f : Fin n → Fin 3) {k : ℕ} (hk : n ≤ k) :
    tailPackTernary f k = 0 := by
  cases n with
  | zero => simp [tailPackTernary]
  | succ m =>
    unfold tailPackTernary
    have hnot : ¬ k < m + 1 := by wr_omega
    simp [hnot]

lemma tailPackTernary_step {n : ℕ} (f : Fin n → Fin 3) {k : ℕ} (hk : k < n) :
    tailPackTernary f k = tailPackTernary f (k + 1) * 3 + (f ⟨k, hk⟩).1 := by
  cases n with
  | zero => wr_omega
  | succ m =>
    conv_lhs => unfold tailPackTernary
    simp only [hk, ↓reduceDIte]
    ring

lemma tailPackTernary_lt {n : ℕ} (f : Fin n → Fin 3) :
    ∀ k ≤ n, tailPackTernary f k < 3 ^ (n - k) := by
  intro k hk
  suffices h : ∀ d, ∀ k, k + d = n → tailPackTernary f k < 3 ^ d by
    exact h (n - k) k (by wr_omega)
  intro d
  induction d with
  | zero =>
    intro k hk'
    rw [tailPackTernary_ge f (by wr_omega)]; simp
  | succ d ih =>
    intro k hk'
    rw [tailPackTernary_step f (by wr_omega)]
    have h1 := ih (k + 1) (by wr_omega)
    have h2 := (f ⟨k, by wr_omega⟩).2
    rw [Nat.pow_succ]
    wr_omega

private lemma tailPackTernary_succ_shift {n : ℕ} (f : Fin (n + 1) → Fin 3) :
    ∀ d, ∀ k, k + d = n →
      tailPackTernary (n := n + 1) f (k + 1) = tailPackTernary (n := n) (fun i => f i.succ) k := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [tailPackTernary_ge f (by wr_omega), tailPackTernary_ge _ (by wr_omega)]
  | succ d ih =>
    intro k hk
    rw [tailPackTernary_step f (by wr_omega), tailPackTernary_step (fun i : Fin n => f i.succ) (by wr_omega)]
    rw [ih (k + 1) (by wr_omega)]
    rfl

lemma tailPackTernary_zero_eq_packTernary :
    ∀ {n : ℕ} (f : Fin n → Fin 3), tailPackTernary f 0 = packTernary f
  | 0, _ => by simp [tailPackTernary, packTernary]
  | n + 1, f => by
    rw [tailPackTernary_step f (Nat.succ_pos n)]
    have hshift := tailPackTernary_succ_shift f n 0 (by wr_omega)
    rw [hshift, tailPackTernary_zero_eq_packTernary (fun i => f i.succ)]
    simp only [packTernary]
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0]; ring

/-- Prefix ternary bag state computed by `witBagCode` after scanning the first `m` bag elements. -/
def bagStatePre (ℓ : ℕ) (B_bag X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1)) (m : ℕ) : List ℕ :=
  (List.range (ℓ + 1)).map fun c =>
    if ∃ v ∈ (B_bag.sort (· ≤ ·)).take m, v ∉ X ∧ (colMap v).1 = c then 2
    else if ∃ v ∈ (B_bag.sort (· ≤ ·)).take m, v ∈ X ∧ (colMap v).1 = c then 1
    else 0

lemma bagStatePre_length (ℓ : ℕ) (B_bag X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1)) (m : ℕ) :
    (bagStatePre ℓ B_bag X colMap m).length = ℓ + 1 := by
  simp [bagStatePre]

lemma bagStatePre_zero (ℓ : ℕ) (B_bag X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1)) :
    bagStatePre ℓ B_bag X colMap 0 = List.replicate (ℓ + 1) 0 := by
  apply List.ext_getElem (by simp [bagStatePre])
  intro i hi _
  simp [bagStatePre]

lemma bagStatePre_full (ℓ : ℕ) (B_bag X : Finset ℕ) (hXB : X ⊆ B_bag)
    (colMap : ℕ → Fin (ℓ + 1)) {c : ℕ} (hc : c < ℓ + 1) :
    (bagStatePre ℓ B_bag X colMap B_bag.card)[c]'(by rw [bagStatePre_length]; exact hc) =
      (bagStateLocal ℓ B_bag X colMap ⟨c, hc⟩).1 := by
  have htake : (B_bag.sort (· ≤ ·)).take B_bag.card = B_bag.sort (· ≤ ·) := by
    rw [← Finset.length_sort (r := (· ≤ ·)) (s := B_bag), List.take_length]
  simp only [bagStatePre, List.getElem_map, List.getElem_range, htake, bagStateLocal]
  have h1 : (∃ v ∈ B_bag.sort (· ≤ ·), v ∉ X ∧ (colMap v).1 = c) ↔
      (∃ v ∈ B_bag \ X, colMap v = ⟨c, hc⟩) := by
    constructor
    · rintro ⟨v, hv, hnotX, hcol⟩
      exact ⟨v, Finset.mem_sdiff.mpr ⟨(Finset.mem_sort _).mp hv, hnotX⟩, Fin.ext hcol⟩
    · rintro ⟨v, hv, hcol⟩
      rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvX⟩
      exact ⟨v, (Finset.mem_sort _).mpr hvB, hvX, congrArg Fin.val hcol⟩
  have h2 : (∃ v ∈ B_bag.sort (· ≤ ·), v ∈ X ∧ (colMap v).1 = c) ↔
      (∃ v ∈ X, colMap v = ⟨c, hc⟩) := by
    constructor
    · rintro ⟨v, _, hvX, hcol⟩; exact ⟨v, hvX, Fin.ext hcol⟩
    · rintro ⟨v, hvX, hcol⟩
      exact ⟨v, (Finset.mem_sort _).mpr (hXB hvX), hvX, congrArg Fin.val hcol⟩
  simp only [Finset.mem_sort] at h1 h2 ⊢
  by_cases ha : ∃ v ∈ B_bag \ X, colMap v = ⟨c, hc⟩
  · have ha' := h1.mpr ha
    rw [ite_eq_left_iff.mpr (fun h => absurd ha' h), ite_eq_left_iff.mpr (fun h => absurd ha h)]
  · have ha' : ¬ ∃ v ∈ B_bag, v ∉ X ∧ (colMap v).1 = c := fun h => ha (h1.mp h)
    by_cases hb : ∃ v ∈ X, colMap v = ⟨c, hc⟩
    · have hb' := h2.mpr hb
      rw [ite_eq_right_iff.mpr (fun h => absurd h ha'), ite_eq_left_iff.mpr (fun h => absurd hb' h),
        ite_eq_right_iff.mpr (fun h => absurd h ha), ite_eq_left_iff.mpr (fun h => absurd hb h)]
    · have hb' : ¬ ∃ v ∈ B_bag, v ∈ X ∧ (colMap v).1 = c := fun h => hb (h2.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h ha'), ite_eq_right_iff.mpr (fun h => absurd h hb'),
        ite_eq_right_iff.mpr (fun h => absurd h ha), ite_eq_right_iff.mpr (fun h => absurd h hb)]

private lemma bagStatePre_set_two {ℓ m : ℕ} {B_bag X : Finset ℕ} {colMap : ℕ → Fin (ℓ + 1)}
    (hm : m < (B_bag.sort (· ≤ ·)).length) (hvX : (B_bag.sort (· ≤ ·))[m]'hm ∉ X) :
    (bagStatePre ℓ B_bag X colMap m).set (colMap ((B_bag.sort (· ≤ ·))[m]'hm)).1 2 =
      bagStatePre ℓ B_bag X colMap (m + 1) := by
  wr_set bs := B_bag.sort (· ≤ ·) with hbs_def
  wr_set v := bs[m]'hm with hv_def
  have htake : bs.take (m + 1) = bs.take m ++ [v] := List.take_succ_eq_append_getElem hm
  apply List.ext_getElem (by simp [bagStatePre_length])
  intro t ht1 ht2
  rw [List.getElem_set]
  simp only [bagStatePre, List.getElem_map, List.getElem_range, ← hbs_def, ← hv_def]
  by_cases htc : (colMap v).1 = t
  · subst htc
    have h2 : ∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = (colMap v).1 :=
      ⟨v, by rw [htake]; simp, hvX, rfl⟩
    simp [h2]
  · have h1 : (∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = t) ↔
        (∃ u ∈ bs.take m, u ∉ X ∧ (colMap u).1 = t) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, h1, h2⟩ => hu.elim (fun hm => ⟨u, hm, h1, h2⟩) (fun heq => absurd (heq ▸ h2) htc),
       fun ⟨u, hu, h1, h2⟩ => ⟨u, Or.inl hu, h1, h2⟩⟩
    have h2 : (∃ u ∈ bs.take (m + 1), u ∈ X ∧ (colMap u).1 = t) ↔
        (∃ u ∈ bs.take m, u ∈ X ∧ (colMap u).1 = t) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, h1, h2⟩ => hu.elim (fun hm => ⟨u, hm, h1, h2⟩) (fun heq => absurd (heq ▸ h2) htc),
       fun ⟨u, hu, h1, h2⟩ => ⟨u, Or.inl hu, h1, h2⟩⟩
    simp only [htc, ↓reduceIte, h1, h2]

private lemma bagStatePre_set_one {ℓ m : ℕ} {B_bag X : Finset ℕ} {colMap : ℕ → Fin (ℓ + 1)}
    (hm : m < (B_bag.sort (· ≤ ·)).length) (hvX : (B_bag.sort (· ≤ ·))[m]'hm ∈ X)
    (hcur0 : (bagStatePre ℓ B_bag X colMap m)[(colMap ((B_bag.sort (· ≤ ·))[m]'hm)).1]'(by
      rw [bagStatePre_length]; exact (colMap _).2) = 0) :
    (bagStatePre ℓ B_bag X colMap m).set (colMap ((B_bag.sort (· ≤ ·))[m]'hm)).1 1 =
      bagStatePre ℓ B_bag X colMap (m + 1) := by
  wr_set bs := B_bag.sort (· ≤ ·) with hbs_def
  wr_set v := bs[m]'hm with hv_def
  have htake : bs.take (m + 1) = bs.take m ++ [v] := List.take_succ_eq_append_getElem hm
  have hno2 : ¬ ∃ u ∈ bs.take m, u ∉ X ∧ (colMap u).1 = (colMap v).1 := by
    intro hex
    simp only [bagStatePre, List.getElem_map, List.getElem_range, ← hbs_def, ← hv_def] at hcur0
    rw [ite_eq_left_iff.mpr (fun h => absurd hex h)] at hcur0; wr_omega
  apply List.ext_getElem (by simp [bagStatePre_length])
  intro t ht1 ht2
  rw [List.getElem_set]
  simp only [bagStatePre, List.getElem_map, List.getElem_range, ← hbs_def, ← hv_def]
  by_cases htc : (colMap v).1 = t
  · subst htc
    have hno2' : ¬ ∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = (colMap v).1 := by
      rintro ⟨u, hu, huX, huc⟩
      rw [htake, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hno2 ⟨u, hu, huX, huc⟩
      · exact huX hvX
    have hyes1 : ∃ u ∈ bs.take (m + 1), u ∈ X ∧ (colMap u).1 = (colMap v).1 :=
      ⟨v, by rw [htake]; simp, hvX, rfl⟩
    simp [hno2', hyes1]
  · have h1 : (∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = t) ↔
        (∃ u ∈ bs.take m, u ∉ X ∧ (colMap u).1 = t) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, h1, h2⟩ => hu.elim (fun hm => ⟨u, hm, h1, h2⟩) (fun heq => absurd (heq ▸ h2) htc),
       fun ⟨u, hu, h1, h2⟩ => ⟨u, Or.inl hu, h1, h2⟩⟩
    have h2 : (∃ u ∈ bs.take (m + 1), u ∈ X ∧ (colMap u).1 = t) ↔
        (∃ u ∈ bs.take m, u ∈ X ∧ (colMap u).1 = t) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, h1, h2⟩ => hu.elim (fun hm => ⟨u, hm, h1, h2⟩) (fun heq => absurd (heq ▸ h2) htc),
       fun ⟨u, hu, h1, h2⟩ => ⟨u, Or.inl hu, h1, h2⟩⟩
    simp only [htc, ↓reduceIte, h1, h2]

private lemma bagStatePre_eq_of_ne_zero {ℓ m : ℕ} {B_bag X : Finset ℕ} {colMap : ℕ → Fin (ℓ + 1)}
    (hm : m < (B_bag.sort (· ≤ ·)).length) (hvX : (B_bag.sort (· ≤ ·))[m]'hm ∈ X)
    (hcur_ne : (bagStatePre ℓ B_bag X colMap m)[(colMap ((B_bag.sort (· ≤ ·))[m]'hm)).1]'(by
      rw [bagStatePre_length]; exact (colMap _).2) ≠ 0) :
    bagStatePre ℓ B_bag X colMap m = bagStatePre ℓ B_bag X colMap (m + 1) := by
  wr_set bs := B_bag.sort (· ≤ ·) with hbs_def
  wr_set v := bs[m]'hm with hv_def
  have htake : bs.take (m + 1) = bs.take m ++ [v] := List.take_succ_eq_append_getElem hm
  apply List.ext_getElem (by simp [bagStatePre_length])
  intro t ht1 ht2
  simp only [bagStatePre, List.getElem_map, List.getElem_range, ← hbs_def]
  by_cases htc : (colMap v).1 = t
  · subst htc
    simp only [bagStatePre, List.getElem_map, List.getElem_range, ← hbs_def, ← hv_def] at hcur_ne
    have heq1 : (∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = (colMap v).1) ↔
        (∃ u ∈ bs.take m, u ∉ X ∧ (colMap u).1 = (colMap v).1) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, huX, huc⟩ => hu.elim (fun hm => ⟨u, hm, huX, huc⟩) (fun heq => absurd (heq ▸ hvX) huX),
        fun ⟨u, hu, huX, huc⟩ => ⟨u, Or.inl hu, huX, huc⟩⟩
    by_cases h2 : ∃ u ∈ bs.take m, u ∉ X ∧ (colMap u).1 = (colMap v).1
    · have h2' := heq1.mpr h2; simp [h2, h2']
    · have h2' : ¬ ∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = (colMap v).1 := fun h => h2 (heq1.mp h)
      have h1 : ∃ u ∈ bs.take m, u ∈ X ∧ (colMap u).1 = (colMap v).1 := by
        by_contra hno1; simp [h2, hno1] at hcur_ne
      have h1' : ∃ u ∈ bs.take (m + 1), u ∈ X ∧ (colMap u).1 = (colMap v).1 :=
        ⟨v, by rw [htake]; simp, hvX, rfl⟩
      simp [h2, h2', h1, h1']
  · have h1 : (∃ u ∈ bs.take (m + 1), u ∉ X ∧ (colMap u).1 = t) ↔
        (∃ u ∈ bs.take m, u ∉ X ∧ (colMap u).1 = t) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, h1, h2⟩ => hu.elim (fun hm => ⟨u, hm, h1, h2⟩) (fun heq => absurd (heq ▸ h2) htc),
       fun ⟨u, hu, h1, h2⟩ => ⟨u, Or.inl hu, h1, h2⟩⟩
    have h2 : (∃ u ∈ bs.take (m + 1), u ∈ X ∧ (colMap u).1 = t) ↔
        (∃ u ∈ bs.take m, u ∈ X ∧ (colMap u).1 = t) := by
      simp only [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨u, hu, h1, h2⟩ => hu.elim (fun hm => ⟨u, hm, h1, h2⟩) (fun heq => absurd (heq ▸ h2) htc),
       fun ⟨u, hu, h1, h2⟩ => ⟨u, Or.inl hu, h1, h2⟩⟩
    simp only [h1, h2]

end Local2Helpers

/-! ## Section 2: Verified `witRestrictEncode` (`O(B^2 + 1)`) -/

section WramWitRestrictEncode

/-- Computes `hornerEncodeLocalCol ℓ (restrictLocalCol ℓ Y colMap)` in `O(B^2 + 1)` time. -/
wram_def witRestrictEncode (idxP encP : ℕ)
    (pBag, lenB, pColBag, pChildAdh, kY, B, pTmpPi) {
  j := 0
  while j < B {
    if j < kY {
      v := mem[pChildAdh + j]
      pos := idxP(pBag, lenB, v)
      c := mem[pColBag + pos]
      mem[pTmpPi + j] := c
    } else {
      mem[pTmpPi + j] := 0
    }
    j := j + 1
  }
  res := encP(pTmpPi, B)
  return res
}

structure WitRestrictIn where
  ℓ : ℕ
  B_bag : Finset ℕ
  Y : Finset ℕ
  colMap : ℕ → Fin (ℓ + 1)

def witRestrictEncodeSpec (ws : ℕ) : Spec WitRestrictIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pColBag : ℕ) (pChildAdh : ℕ) (pTmpPi : ℕ),
      let B := d.ℓ + 1
      ⌜args = [pBag, d.B_bag.card, pColBag, pChildAdh, d.Y.card, B, pTmpPi] ∧
        d.Y ⊆ d.B_bag ∧ d.B_bag.card ≤ B ∧ B ^ B + B + 16 < 2 ^ ws⌝ *
      Assn.list pBag (d.B_bag.sort (· ≤ ·)) *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pChildAdh (d.Y.sort (· ≤ ·)) *
      Assn.block pTmpPi B
  post := fun d args o =>
    ⨆ (pBag : ℕ) (pColBag : ℕ) (pChildAdh : ℕ) (pTmpPi : ℕ),
      let B := d.ℓ + 1
      ⌜args = [pBag, d.B_bag.card, pColBag, pChildAdh, d.Y.card, B, pTmpPi] ∧
        o = hornerEncodeLocalCol d.ℓ (restrictLocalCol d.ℓ d.Y d.colMap)⌝ *
      Assn.list pBag (d.B_bag.sort (· ≤ ·)) *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pChildAdh (d.Y.sort (· ≤ ·)) *
      Assn.block pTmpPi B

set_option maxHeartbeats 1200000 in
theorem witRestrictEncode_meets {ws : ℕ} {prog : Program} {f idxP encP : ℕ}
    (hp_proc : prog.procs[f]? = some (witRestrictEncode idxP encP))
    (hidx : Meets ws prog idxP ((witIdxInSortedSpec ws).withCost fun (xs, _) _ => 45 * xs.length + 25))
    (henc : Meets ws prog encP ((witEncodeLocalColSpec ws).withCost fun (B, _) _ => 50 * B + 25)) :
    Meets ws prog f ((witRestrictEncodeSpec ws).withCost fun d _ =>
      50 * (d.ℓ + 1) * (d.ℓ + 1) + 180 * (d.ℓ + 1) + 100) := by
  sep_enter ⟨ℓ, B_bag, Y, colMap⟩ with hYB hBcard hpow_ws
  sep_apply (show Assn.block pTmpPi (ℓ + 1) = ⨆ lT : List ℕ, ⌜lT.length = ℓ + 1⌝ * Assn.list pTmpPi lT from rfl)
  sep_words
  let B := ℓ + 1
  wr_set bs := B_bag.sort (· ≤ ·)
  wr_set ys := Y.sort (· ≤ ·)
  wr_set colL := bs.map fun v => (colMap v).1
  wr_set piR := localColDigits ℓ (restrictLocalCol ℓ Y colMap)
  have hYcard : Y.card ≤ B := le_trans (Finset.card_le_card hYB) hBcard
  have hbs_len : bs.length = B_bag.card := Finset.length_sort _
  have hys_len : ys.length = Y.card := Finset.length_sort _
  have hcol_len : colL.length = B_bag.card := by simp [colL, hbs_len]
  have hpiR_len : piR.length = B := localColDigits_length _ _
  have hpB_end : 0 < B_bag.card → pBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < B_bag.card → pColBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpY_end : 0 < Y.card → pChildAdh + Y.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpT_end : pTmpPi + B ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pTmpPi) h)
  have h1 : 1 < 2 ^ ws := by
    have := Nat.zero_le (B ^ B); wr_linarith
  have hcost_in : (45 * (B_bag.card : ℤ) + 100) * ((B : ℤ) - (0 : ℕ)) + (50 * (B : ℤ) + 60) ≤
      ((50 * (ℓ + 1) * (ℓ + 1) + 180 * (ℓ + 1) + 100 : ℕ) : ℤ) - 10 := by
    have hB' : (B_bag.card : ℤ) ≤ (B : ℤ) := by exact_mod_cast hBcard
    have hBeq : (B : ℤ) = (ℓ : ℤ) + 1 := by simp [B]
    push_cast; wr_nlinarith
  sep_step -- j := 0
  sep_apply (show Assn.block pTmpPi B = Assn.list pTmpPi (piR.take 0) * Assn.block (pTmpPi + 0) (B - 0) by simp)
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    (⟨[pBag, B_bag.card, pColBag, pChildAdh, Y.card, B, pTmpPi,
        k, st.2.1, st.2.2.1, st.2.2.2, 0],
      k ≤ B,
      (45 * B_bag.card + 100) * (B - k) + (50 * B + 60),
      [Assn.list pBag bs, Assn.list pColBag colL, Assn.list pChildAdh ys,
       Assn.list pTmpPi (piR.take k), Assn.block (pTmpPi + k) (B - k)]⟩ : SInv))
    (fun st => B - st.1)
    from (0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < B := by wr_omega
    have hk_piR : k < piR.length := by rw [hpiR_len]; exact hk_lt
    have htake_len : (piR.take k).length = k := by simp [hpiR_len]; wr_omega
    have htake_succ : piR.take (k + 1) = piR.take k ++ [piR[k]'hk_piR] :=
      List.take_succ_eq_append_getElem hk_piR
    have hstep_z : ((45 * (B_bag.card : ℤ) + 100) * ((B : ℤ) - (k : ℤ))) -
        ((45 * (B_bag.card : ℤ) + 100) * ((B : ℤ) - ((k + 1 : ℕ) : ℤ))) =
        45 * (B_bag.card : ℤ) + 100 := by push_cast; ring
    have hsplit : Assn.block (pTmpPi + k) (B - k) =
        Assn.block (pTmpPi + k) 1 * Assn.block (pTmpPi + (k + 1)) (B - (k + 1)) := by
      conv_rhs => rw [show pTmpPi + (k + 1) = pTmpPi + k + 1 by wr_omega, ← Assn.block_add]
      congr 1; wr_omega
    sep_apply hsplit; sep_apply (block_one_pts_wl2 (pTmpPi + k))
    sep_step -- if j < kY
    · have hk_ys : k < ys.length := by rw [hys_len]; exact hcond_1
      wr_set v := ys[k]'hk_ys
      have hvY : v ∈ Y := (Finset.mem_sort _).mp (List.getElem_mem hk_ys)
      have hvbs : v ∈ bs := (Finset.mem_sort _).mpr (hYB hvY)
      have hidx_lt : natIdxOf v bs < B_bag.card := by rw [← hbs_len]; exact natIdxOf_lt hvbs
      sep_step; sep_step -- seq_assoc, v := mem[pChildAdh + j]
      sep_step -- seq_assoc
      sep_step from (bs, v)
      have hpos_eq : pos = natIdxOf v bs := by rw [hpos]; simp [hvbs]
      have hpos_lt : pos < colL.length := by rw [hcol_len, hpos_eq]; exact hidx_lt
      have hval_eq : colL[pos]'hpos_lt = piR[k]'hk_piR := by
        have hr := restrictLocalCol_digits_getElem (colMap := colMap) hYB hk_lt
        simp only [hcond_1, ↓reduceDIte] at hr
        rw [show piR[k]'hk_piR = _ from hr]
        simp only [colL, hpos_eq, v, ys, bs]
      sep_step; sep_step; sep_step -- seq_assoc, c := mem[pColBag + pos], mem[pTmpPi + j] := c
      sep_apply (show Assn.list pTmpPi (piR.take k) * ((pTmpPi + k) ↦ colL[pos]'hpos_lt) =
          Assn.list pTmpPi (piR.take (k + 1)) by
        rw [hval_eq, htake_succ, Assn.list_append, htake_len, Assn.list_cons, Assn.list_nil, mul_one])
      sep_step -- j := j + 1
    · have hval_eq : 0 = piR[k]'hk_piR := by
        have hr := restrictLocalCol_digits_getElem (colMap := colMap) hYB hk_lt
        have hnot : ¬ k < Y.card := by wr_omega
        simp only [hnot, ↓reduceDIte] at hr
        exact hr.symm
      sep_step -- mem[pTmpPi + j] := 0
      sep_apply (show Assn.list pTmpPi (piR.take k) * ((pTmpPi + k) ↦ 0) =
          Assn.list pTmpPi (piR.take (k + 1)) by
        rw [hval_eq, htake_succ, Assn.list_append, htake_len, Assn.list_cons, Assn.list_nil, mul_one])
      sep_step -- j := j + 1
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = B := by wr_omega
    subst hk_eq
    sep_apply (show Assn.block (pTmpPi + B) (B - B) = 1 by rw [Nat.sub_self]; exact Assn.block_zero _)
    sep_apply (show Assn.list pTmpPi (piR.take B) = Assn.list pTmpPi piR by
      rw [← hpiR_len, List.take_length])
    have hdigits_lt : ∀ i < B, piR.getD i 0 < B := fun i hi => by
      rw [show piR.getD i 0 = (restrictLocalCol ℓ Y colMap ⟨i, hi⟩).1 from localColDigits_getD ℓ _ ⟨i, hi⟩]
      exact (restrictLocalCol ℓ Y colMap ⟨i, hi⟩).2
    sep_step from (B, piR)
    have hhorner_eq : hornerBaseB B piR B = hornerEncodeLocalCol ℓ (restrictLocalCol ℓ Y colMap) := rfl
    sep_apply (Assn.list_le_block (a := pTmpPi) (l := piR) hpiR_len)
    sep_step -- return res

end WramWitRestrictEncode

/-! ## Section 3: Verified `witBagCode` (`O(B + 1)`) -/

section WramWitBagCode

/-- Computes `packTernary (bagStateLocal ℓ B_bag X colMap)` (`= (codeBag ...).1`) in `O(B + 1)` time. -/
wram_def witBagCode (pColBag, pIsX, lenB, B, pSt) {
  c := 0
  while c < B {
    mem[pSt + c] := 0
    c := c + 1
  }
  i := 0
  while i < lenB {
    c := mem[pColBag + i]
    ix := mem[pIsX + i]
    if ix == 0 {
      mem[pSt + c] := 2
    } else {
      cur := mem[pSt + c]
      if cur == 0 {
        mem[pSt + c] := 1
      }
    }
    i := i + 1
  }
  acc := 0
  k := B
  while 0 < k {
    k := k - 1
    t := mem[pSt + k]
    acc := acc * 3 + t
  }
  return acc
}

structure WitBagCodeIn where
  ℓ : ℕ
  B_bag : Finset ℕ
  X : Finset ℕ
  colMap : ℕ → Fin (ℓ + 1)

def witBagCodeSpec (ws : ℕ) : Spec WitBagCodeIn where
  pre := fun d args =>
    ⨆ (pColBag : ℕ) (pIsX : ℕ) (pSt : ℕ),
      let B := d.ℓ + 1
      ⌜args = [pColBag, pIsX, d.B_bag.card, B, pSt] ∧
        d.X ⊆ d.B_bag ∧ d.B_bag.card ≤ B ∧ 3 ^ B + 16 < 2 ^ ws⌝ *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pIsX ((d.B_bag.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.block pSt B
  post := fun d args o =>
    ⨆ (pColBag : ℕ) (pIsX : ℕ) (pSt : ℕ),
      let B := d.ℓ + 1
      ⌜args = [pColBag, pIsX, d.B_bag.card, B, pSt] ∧
        o = packTernary (bagStateLocal d.ℓ d.B_bag d.X d.colMap)⌝ *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pIsX ((d.B_bag.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.block pSt B

set_option maxHeartbeats 1200000 in
theorem witBagCode_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp_proc : prog.procs[f]? = some witBagCode) :
    Meets ws prog f ((witBagCodeSpec ws).withCost fun d _ => 220 * (d.ℓ + 1) + 120) := by
  sep_enter ⟨ℓ, B_bag, X, colMap⟩ with hXB hBcard hpow3_ws
  sep_apply (show Assn.block pSt (ℓ + 1) = ⨆ lS : List ℕ, ⌜lS.length = ℓ + 1⌝ * Assn.list pSt lS from rfl)
  sep_words
  let B := ℓ + 1
  wr_set bs := B_bag.sort (· ≤ ·)
  wr_set colL := bs.map fun v => (colMap v).1
  wr_set isXL := bs.map fun v => if v ∈ X then 1 else 0
  have hbs_len : bs.length = B_bag.card := Finset.length_sort _
  have hcol_len : colL.length = B_bag.card := by simp [colL, hbs_len]
  have hisX_len : isXL.length = B_bag.card := by simp [isXL, hbs_len]
  have hpC_end : 0 < B_bag.card → pColBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpI_end : 0 < B_bag.card → pIsX + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpS_end : pSt + B ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pSt) h)
  have h16 : 16 < 2 ^ ws := by have := Nat.zero_le (3 ^ B); wr_linarith
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  -- Loop 1: zero `pSt[0..B)`
  sep_step -- c := 0
  sep_apply (show Assn.block pSt B = Assn.list pSt (List.replicate 0 0) * Assn.block (pSt + 0) (B - 0) by simp)
  sep_while (fun k : ℕ =>
    (⟨[pColBag, pIsX, B_bag.card, B, pSt, k, 0, 0, 0, 0, 0, 0],
      k ≤ B,
      45 * (B - k) + 170 * B + 100,
      [Assn.list pColBag colL, Assn.list pIsX isXL,
       Assn.list pSt (List.replicate k 0), Assn.block (pSt + k) (B - k)]⟩ : SInv))
    (fun k => B - k)
    from 0 with k
  · have hsplit : Assn.block (pSt + k) (B - k) =
        Assn.block (pSt + k) 1 * Assn.block (pSt + (k + 1)) (B - (k + 1)) := by
      conv_rhs => rw [show pSt + (k + 1) = pSt + k + 1 by wr_omega, ← Assn.block_add]
      congr 1; wr_omega
    sep_apply hsplit; sep_apply (block_one_pts_wl2 (pSt + k))
    sep_step -- mem[pSt + c] := 0
    sep_apply (show Assn.list pSt (List.replicate k 0) * ((pSt + k) ↦ 0) =
        Assn.list pSt (List.replicate (k + 1) 0) by
      rw [List.replicate_succ', Assn.list_append, List.length_replicate, Assn.list_cons, Assn.list_nil, mul_one])
    sep_step -- c := c + 1
  · have hk_eq : k = B := by wr_omega
    subst hk_eq
    sep_apply (show Assn.block (pSt + B) (B - B) = 1 by rw [Nat.sub_self]; exact Assn.block_zero _)
    sep_apply (show Assn.list pSt (List.replicate B 0) = Assn.list pSt (bagStatePre ℓ B_bag X colMap 0) by
      rw [bagStatePre_zero])
    -- Loop 2: populate `pSt` from `pColBag` and `pIsX`
    sep_step -- i := 0
    sep_while (fun st2 : ℕ × ℕ × ℕ × ℕ =>
      let m := st2.1
      (⟨[pColBag, pIsX, B_bag.card, B, pSt, st2.2.1, m, st2.2.2.1, st2.2.2.2, 0, 0, 0],
        m ≤ B_bag.card,
        90 * (B_bag.card - m) + 75 * B + 60,
        [Assn.list pColBag colL, Assn.list pIsX isXL,
         Assn.list pSt (bagStatePre ℓ B_bag X colMap m)]⟩ : SInv))
      (fun st2 => B_bag.card - st2.1)
      from (0, B, 0, 0) with st2
    · rcases st2 with ⟨m, _, _, _⟩
      dsimp only at hinv_1 hcond_1 ⊢
      have hm_lt : m < B_bag.card := by wr_omega
      have hm_bs : m < bs.length := by rw [hbs_len]; exact hm_lt
      wr_set v := bs[m]'hm_bs
      have htake_succ : bs.take (m + 1) = bs.take m ++ [v] := List.take_succ_eq_append_getElem hm_bs
      have hc_eq : colL[m]'(by rw [hcol_len]; exact hm_lt) = (colMap v).1 := by simp [colL, v]
      have hix_eq : isXL[m]'(by rw [hisX_len]; exact hm_lt) = if v ∈ X then 1 else 0 := by simp [isXL, v]
      have hcol_lt : (colMap v).1 < B := (colMap v).2
      have hst_len : (bagStatePre ℓ B_bag X colMap m).length = B := bagStatePre_length ℓ B_bag X colMap m
      sep_step -- c := mem[pColBag + i]
      sep_step -- ix := mem[pIsX + i]
      sep_step -- if ix == 0
      · have hvX : v ∉ X := by
          intro hmem; rw [hix_eq, ite_eq_left_iff.mpr (fun h => absurd hmem h)] at hcond_2; wr_omega
        have hset := bagStatePre_set_two (colMap := colMap) hm_bs hvX
        sep_step -- mem[pSt + c] := 2
        sep_apply (show Assn.list pSt ((bagStatePre ℓ B_bag X colMap m).set (colL[m]'(by rw [hcol_len]; exact hm_lt)) 2) =
            Assn.list pSt (bagStatePre ℓ B_bag X colMap (m + 1)) by rw [hc_eq]; exact congrArg _ hset)
        sep_step -- i := i + 1
      · have hvX : v ∈ X := by
          by_contra hnot; rw [hix_eq, ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hcond_2; wr_omega
        sep_step; sep_step -- seq_assoc, cur := mem[pSt + c]
        sep_step -- if cur == 0
        · have hcur0 : (bagStatePre ℓ B_bag X colMap m)[(colMap v).1]'(by rw [hst_len]; exact hcol_lt) = 0 := by
            rw [hcur] at hcond_3; simpa only [hc_eq] using hcond_3
          have hset := bagStatePre_set_one (colMap := colMap) hm_bs hvX hcur0
          sep_step -- mem[pSt + c] := 1
          sep_apply (show Assn.list pSt ((bagStatePre ℓ B_bag X colMap m).set (colL[m]'(by rw [hcol_len]; exact hm_lt)) 1) =
              Assn.list pSt (bagStatePre ℓ B_bag X colMap (m + 1)) by rw [hc_eq]; exact congrArg _ hset)
          sep_step -- i := i + 1
        · have hcur_ne : (bagStatePre ℓ B_bag X colMap m)[(colMap v).1]'(by rw [hst_len]; exact hcol_lt) ≠ 0 := by
            rw [hcur] at hcond_3; simpa only [hc_eq] using hcond_3
          have hsame := bagStatePre_eq_of_ne_zero (colMap := colMap) hm_bs hvX hcur_ne
          sep_step -- skip
          sep_apply (show Assn.list pSt (bagStatePre ℓ B_bag X colMap m) =
              Assn.list pSt (bagStatePre ℓ B_bag X colMap (m + 1)) by rw [hsame])
          sep_step -- i := i + 1
    · rcases st2 with ⟨m, cVal, ixVal, curVal⟩
      dsimp only at hinv_1 hcond_1 ⊢
      have hm_eq : m = B_bag.card := by wr_omega
      subst hm_eq
      -- Loop 3: reverse Horner ternary packing
      let fSt : Fin B → Fin 3 := bagStateLocal ℓ B_bag X colMap
      have hacc0 : (0 : ℕ) = tailPackTernary fSt B := (tailPackTernary_ge fSt le_rfl).symm
      sep_step -- acc := 0
      sep_step -- k := B
      sep_while (fun st3 : ℕ × ℕ =>
        let r := st3.1
        (⟨[pColBag, pIsX, B_bag.card, B, pSt, cVal, B_bag.card, ixVal, curVal,
            tailPackTernary fSt r, r, st3.2],
          r ≤ B,
          65 * r + 25,
          [Assn.list pColBag colL, Assn.list pIsX isXL,
           Assn.list pSt (bagStatePre ℓ B_bag X colMap B_bag.card)]⟩ : SInv))
        (fun st3 => st3.1)
        from (B, 0) with st3
      · rcases st3 with ⟨r, _⟩
        dsimp only at hinv_2 hcond_2 ⊢
        have hr_pos : 0 < r := by wr_omega
        have hr1_lt : r - 1 < B := by wr_omega
        have hst_len : (bagStatePre ℓ B_bag X colMap B_bag.card).length = B :=
          bagStatePre_length ℓ B_bag X colMap B_bag.card
        have ht_eq : (bagStatePre ℓ B_bag X colMap B_bag.card)[r - 1]'(by rw [hst_len]; exact hr1_lt) =
            (fSt ⟨r - 1, hr1_lt⟩).1 :=
          bagStatePre_full ℓ B_bag X hXB colMap hr1_lt
        have hstep_tp : tailPackTernary fSt (r - 1) =
            tailPackTernary fSt r * 3 + (fSt ⟨r - 1, hr1_lt⟩).1 := by
          have h := tailPackTernary_step fSt hr1_lt
          rwa [show r - 1 + 1 = r by wr_omega] at h
        have htp_lt : tailPackTernary fSt (r - 1) < 3 ^ B := by
          have h1 := tailPackTernary_lt fSt (r - 1) (by wr_omega)
          have h2 : 3 ^ (B - (r - 1)) ≤ 3 ^ B := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
          wr_omega
        have hmul_ws : tailPackTernary fSt r * 3 < 2 ^ ws := by
          have : tailPackTernary fSt r * 3 ≤ tailPackTernary fSt (r - 1) := by wr_omega
          wr_linarith
        have hadd_ws : tailPackTernary fSt r * 3 + (fSt ⟨r - 1, hr1_lt⟩).1 < 2 ^ ws := by
          wr_linarith
        sep_step -- k := k - 1
        sep_step -- t := mem[pSt + k]
        sep_step -- acc := acc * 3 + t
      · rcases st3 with ⟨r, _⟩
        dsimp only at hinv_2 hcond_2 ⊢
        have hr_eq : r = 0 := by wr_omega
        subst hr_eq
        have htp0 : tailPackTernary fSt 0 = packTernary fSt := tailPackTernary_zero_eq_packTernary fSt
        sep_apply (Assn.list_le_block (a := pSt) (l := bagStatePre ℓ B_bag X colMap B_bag.card)
          (bagStatePre_length ℓ B_bag X colMap B_bag.card))
        sep_step -- return acc

end WramWitBagCode

/-! ## Section 4: Verified `witFillBorn` and `witFillEdges` (`O(B^2 + 1)`) -/

section WramWitFillChain

/-- Fills `pBornVerts[0..nBorn)` with `(B \ X).sort (· ≤ ·)` and `pCodes[0..nBorn)` with the
corresponding vertex codes `codeVert (colMap v) (vcol v)`, returning `nBorn`. -/
wram_def witFillBorn (pBag, lenB, pColBag, pIsX, pow3, lv, pVcol, pBornVerts, pCodes) {
  nBorn := 0
  i := 0
  while i < lenB {
    ix := mem[pIsX + i]
    if ix == 0 {
      v := mem[pBag + i]
      c := mem[pColBag + i]
      lbl := mem[pVcol + v]
      mem[pBornVerts + nBorn] := v
      mem[pCodes + nBorn] := pow3 + 1 + c * lv + lbl
      nBorn := nBorn + 1
    }
    i := i + 1
  }
  return nBorn
}

structure WitFillBornIn where
  ℓ : ℕ
  numColors : ℕ
  n : ℕ
  vcol : ℕ → Fin (2 ^ numColors)
  B_bag : Finset ℕ
  X : Finset ℕ
  colMap : ℕ → Fin (ℓ + 1)
  codesCap : ℕ

def witFillBornSpec (ws : ℕ) : Spec WitFillBornIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pColBag : ℕ) (pIsX : ℕ) (pVcol : ℕ) (pBornVerts : ℕ) (pCodes : ℕ),
      let B := d.ℓ + 1
      let pow3 := 3 ^ B
      let lv := 2 ^ d.numColors
      let vcolL := (List.range d.n).map fun v => (d.vcol v).1
      ⌜args = [pBag, d.B_bag.card, pColBag, pIsX, pow3, lv, pVcol, pBornVerts, pCodes] ∧
        d.X ⊆ d.B_bag ∧ d.B_bag.card ≤ B ∧ (∀ v ∈ d.B_bag, v < d.n) ∧
        d.B_bag.card ≤ d.codesCap ∧ d.codesCap + 16 < 2 ^ ws ∧
        treeAlphabetSize d.ℓ lv 1 + 16 < 2 ^ ws⌝ *
      Assn.list pBag (d.B_bag.sort (· ≤ ·)) *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pIsX ((d.B_bag.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.list pVcol vcolL *
      Assn.block pBornVerts B *
      Assn.block pCodes d.codesCap
  post := fun d args o =>
    ⨆ (pBag : ℕ) (pColBag : ℕ) (pIsX : ℕ) (pVcol : ℕ) (pBornVerts : ℕ) (pCodes : ℕ),
      let B := d.ℓ + 1
      let pow3 := 3 ^ B
      let lv := 2 ^ d.numColors
      let vcolL := (List.range d.n).map fun v => (d.vcol v).1
      let born := (d.B_bag \ d.X).sort (· ≤ ·)
      let bornCodes := born.map fun v => (codeVert (k := d.ℓ) (lv := lv) (le := 1) (d.colMap v) (d.vcol v)).1
      ⌜args = [pBag, d.B_bag.card, pColBag, pIsX, pow3, lv, pVcol, pBornVerts, pCodes] ∧
        o = born.length⌝ *
      Assn.list pBag (d.B_bag.sort (· ≤ ·)) *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pIsX ((d.B_bag.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.list pVcol vcolL *
      Assn.list pBornVerts born *
      Assn.block (pBornVerts + born.length) (B - born.length) *
      Assn.list pCodes bornCodes *
      Assn.block (pCodes + born.length) (d.codesCap - born.length)

set_option maxHeartbeats 1200000 in
theorem witFillBorn_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp_proc : prog.procs[f]? = some witFillBorn) :
    Meets ws prog f ((witFillBornSpec ws).withCost fun d _ => 110 * (d.ℓ + 1) + 50) := by
  sep_enter ⟨ℓ, numColors, n, vcol, B_bag, X, colMap, codesCap⟩ with hXB hBcard hB_lt hcap hcap_ws hsig_ws
  sep_apply (show Assn.block pBornVerts (ℓ + 1) = ⨆ lBV : List ℕ, ⌜lBV.length = ℓ + 1⌝ * Assn.list pBornVerts lBV from rfl)
  sep_apply (show Assn.block pCodes codesCap = ⨆ lCd : List ℕ, ⌜lCd.length = codesCap⌝ * Assn.list pCodes lCd from rfl)
  sep_words
  let B := ℓ + 1
  let pow3 := 3 ^ B
  let lv := 2 ^ numColors
  wr_set bs := B_bag.sort (· ≤ ·)
  wr_set colL := bs.map fun v => (colMap v).1
  wr_set isXL := bs.map fun v => if v ∈ X then 1 else 0
  wr_set vcolL := (List.range n).map fun v => (vcol v).1
  have hbs_len : bs.length = B_bag.card := Finset.length_sort _
  have hcol_len : colL.length = B_bag.card := by simp [colL, hbs_len]
  have hisX_len : isXL.length = B_bag.card := by simp [isXL, hbs_len]
  have hvcol_len : vcolL.length = n := by simp [vcolL]
  have hpB_end : 0 < B_bag.card → pBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < B_bag.card → pColBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpI_end : 0 < B_bag.card → pIsX + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpV_end : 0 < n → pVcol + n ≤ 2 ^ ws := fun hpos => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBV_end : pBornVerts + B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpCd_end : 0 < codesCap → pCodes + codesCap ≤ 2 ^ ws := fun hpos => by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pBornVerts) h)
  sep_apply (Assn.list_le_block (a := pCodes) h_1)
  have h16 : 16 < 2 ^ ws := by
    have := Nat.zero_le (treeAlphabetSize ℓ lv 1); wr_linarith
  have h1 : 1 < 2 ^ ws := by wr_omega
  let bornPre : ℕ → List ℕ := fun k => (bs.take k).filter fun v => decide (v ∉ X)
  let codePre : ℕ → List ℕ := fun k =>
    (bornPre k).map fun v => (codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).1
  have hbp_le : ∀ k ≤ B_bag.card, (bornPre k).length ≤ k := fun k _ =>
    le_trans (List.length_filter_le _ _) (by simp)
  sep_step -- nBorn := 0
  sep_step -- i := 0
  sep_apply (show Assn.block pBornVerts B =
      Assn.list pBornVerts (bornPre 0) * Assn.block (pBornVerts + (bornPre 0).length) (B - (bornPre 0).length) by
    simp [bornPre])
  sep_apply (show Assn.block pCodes codesCap =
      Assn.list pCodes (codePre 0) * Assn.block (pCodes + (bornPre 0).length) (codesCap - (bornPre 0).length) by
    simp [codePre, bornPre])
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    let nb := (bornPre k).length
    (⟨[pBag, B_bag.card, pColBag, pIsX, pow3, lv, pVcol, pBornVerts, pCodes,
        nb, k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      k ≤ B_bag.card,
      105 * (B_bag.card - k) + 25,
      [Assn.list pBag bs, Assn.list pColBag colL, Assn.list pIsX isXL, Assn.list pVcol vcolL,
       Assn.list pBornVerts (bornPre k), Assn.block (pBornVerts + nb) (B - nb),
       Assn.list pCodes (codePre k), Assn.block (pCodes + nb) (codesCap - nb)]⟩ : SInv))
    (fun st => B_bag.card - st.1)
    from (0, 0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < B_bag.card := by wr_omega
    have hk_bs : k < bs.length := by rw [hbs_len]; exact hk_lt
    wr_set v := bs[k]'hk_bs
    have hvB : v ∈ B_bag := (Finset.mem_sort _).mp (List.getElem_mem hk_bs)
    have hv_lt : v < n := hB_lt v hvB
    have hnb_le : (bornPre k).length ≤ k := hbp_le k hinv
    have htake_succ : bs.take (k + 1) = bs.take k ++ [v] := List.take_succ_eq_append_getElem hk_bs
    have hix_eq : isXL[k]'(by rw [hisX_len]; exact hk_lt) = if v ∈ X then 1 else 0 := by simp [isXL, v]
    have hc_eq : colL[k]'(by rw [hcol_len]; exact hk_lt) = (colMap v).1 := by simp [colL, v]
    have hlbl_eq : vcolL[v]'(by rw [hvcol_len]; exact hv_lt) = (vcol v).1 := by simp [vcolL, hv_lt]
    sep_step -- ix := mem[pIsX + i]
    sep_step -- if ix == 0
    · have hvX : v ∉ X := by intro hmem; rw [hix_eq, if_pos hmem] at hcond_1; wr_omega
      have hbp_succ : bornPre (k + 1) = bornPre k ++ [v] := by
        simp [bornPre, htake_succ, List.filter_append, hvX]
      have hcp_succ : codePre (k + 1) =
          codePre k ++ [(codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).1] := by
        simp [codePre, hbp_succ]
      have hcp_len : (codePre k).length = (bornPre k).length := by simp [codePre]
      have hcv_lt : (codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).1 < treeAlphabetSize ℓ lv 1 :=
        (codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).2
      have hcv_val : pow3 + 1 + (colMap v).1 * lv + (vcol v).1 =
          (codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).1 := rfl
      have hws4 : pow3 + 1 + (colMap v).1 * lv + (vcol v).1 < 2 ^ ws := by
        rw [hcv_val]; exact lt_trans hcv_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hsig_ws)
      have hws3 : pow3 + 1 + (colMap v).1 * lv < 2 ^ ws :=
        lt_of_le_of_lt (Nat.le_add_right _ _) hws4
      have hws1 : pow3 + 1 < 2 ^ ws :=
        lt_of_le_of_lt (Nat.le_add_right _ _) hws3
      have hws2 : (colMap v).1 * lv < 2 ^ ws :=
        lt_of_le_of_lt (Nat.le_add_left _ _) hws3
      have hws4' : pow3 + 1 + colL[k]'(by rw [hcol_len]; exact hk_lt) * lv +
          vcolL[bs[k]'hk_bs]'(by rw [hvcol_len]; exact hv_lt) < 2 ^ ws := by
        rw [hc_eq]; change pow3 + 1 + (colMap v).1 * lv + vcolL[v]'(by rw [hvcol_len]; exact hv_lt) < 2 ^ ws
        rw [hlbl_eq]; exact hws4
      have hws3' : pow3 + 1 + colL[k]'(by rw [hcol_len]; exact hk_lt) * lv < 2 ^ ws := by
        rw [hc_eq]; exact hws3
      have hws2' : colL[k]'(by rw [hcol_len]; exact hk_lt) * lv < 2 ^ ws := by
        rw [hc_eq]; exact hws2
      have hsplitBV : Assn.block (pBornVerts + (bornPre k).length) (B - (bornPre k).length) =
          Assn.block (pBornVerts + (bornPre k).length) 1 *
          Assn.block (pBornVerts + ((bornPre k).length + 1)) (B - ((bornPre k).length + 1)) := by
        conv_rhs => rw [show pBornVerts + ((bornPre k).length + 1) = pBornVerts + (bornPre k).length + 1 by wr_omega, ← Assn.block_add]
        congr 1; wr_omega
      have hsplitCd : Assn.block (pCodes + (bornPre k).length) (codesCap - (bornPre k).length) =
          Assn.block (pCodes + (bornPre k).length) 1 *
          Assn.block (pCodes + ((bornPre k).length + 1)) (codesCap - ((bornPre k).length + 1)) := by
        conv_rhs => rw [show pCodes + ((bornPre k).length + 1) = pCodes + (bornPre k).length + 1 by wr_omega, ← Assn.block_add]
        congr 1; wr_omega
      sep_apply hsplitBV; sep_apply (block_one_pts_wl2 (pBornVerts + (bornPre k).length))
      sep_apply hsplitCd; sep_apply (block_one_pts_wl2 (pCodes + (bornPre k).length))
      sep_step; sep_step -- seq_assoc, v := mem[pBag + i]
      sep_step; sep_step -- seq_assoc, c := mem[pColBag + i]
      sep_step; sep_step -- seq_assoc, lbl := mem[pVcol + v]
      sep_step; sep_step -- seq_assoc, mem[pBornVerts + nBorn] := v
      sep_step; sep_step -- seq_assoc, mem[pCodes + nBorn] := ...
      sep_step -- nBorn := nBorn + 1
      have hnb_succ : nBorn = (bornPre (k + 1)).length := by rw [hnBorn, hbp_succ]; simp
      subst hnb_succ
      sep_apply (show Assn.list pBornVerts (bornPre k) * ((pBornVerts + (bornPre k).length) ↦ v) =
          Assn.list pBornVerts (bornPre (k + 1)) by
        rw [hbp_succ, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
      sep_apply (show Assn.block (pBornVerts + ((bornPre k).length + 1)) (B - ((bornPre k).length + 1)) =
          Assn.block (pBornVerts + (bornPre (k + 1)).length) (B - (bornPre (k + 1)).length) by
        rw [hbp_succ]; simp)
      sep_apply (show Assn.list pCodes (codePre k) *
            ((pCodes + (bornPre k).length) ↦ (pow3 + 1 + colL[k]'(by rw [hcol_len]; exact hk_lt) * lv + lbl)) =
          Assn.list pCodes (codePre (k + 1)) by
        rw [hlbl, hc_eq, hlbl_eq, hcv_val, hcp_succ, Assn.list_append, hcp_len, Assn.list_cons, Assn.list_nil, mul_one])
      sep_apply (show Assn.block (pCodes + ((bornPre k).length + 1)) (codesCap - ((bornPre k).length + 1)) =
          Assn.block (pCodes + (bornPre (k + 1)).length) (codesCap - (bornPre (k + 1)).length) by
        rw [hbp_succ]; simp)
      sep_step -- i := i + 1
    · have hvX : v ∈ X := by by_contra hnot; rw [hix_eq, if_neg hnot] at hcond_1; wr_omega
      have hbp_succ : bornPre (k + 1) = bornPre k := by
        simp [bornPre, htake_succ, List.filter_append, hvX]
      have hcp_succ : codePre (k + 1) = codePre k := by simp [codePre, hbp_succ]
      sep_step -- skip
      sep_apply (show Assn.list pBornVerts (bornPre k) = Assn.list pBornVerts (bornPre (k + 1)) by rw [hbp_succ])
      sep_apply (show Assn.block (pBornVerts + (bornPre k).length) (B - (bornPre k).length) =
          Assn.block (pBornVerts + (bornPre (k + 1)).length) (B - (bornPre (k + 1)).length) by rw [hbp_succ])
      sep_apply (show Assn.list pCodes (codePre k) = Assn.list pCodes (codePre (k + 1)) by rw [hcp_succ])
      sep_apply (show Assn.block (pCodes + (bornPre k).length) (codesCap - (bornPre k).length) =
          Assn.block (pCodes + (bornPre (k + 1)).length) (codesCap - (bornPre (k + 1)).length) by rw [hbp_succ])
      sep_step -- i := i + 1
  · rcases st with ⟨k, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = B_bag.card := by wr_omega
    subst hk_eq
    have hbp_full : bornPre B_bag.card = (B_bag \ X).sort (· ≤ ·) := by
      simp only [bornPre, ← hbs_len, List.take_length]
      exact (sorted_sdiff_eq_filter B_bag X).symm
    have hcp_full : codePre B_bag.card =
        ((B_bag \ X).sort (· ≤ ·)).map fun v => (codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).1 := by
      simp only [codePre, hbp_full]
    sep_apply (show Assn.list pBornVerts (bornPre B_bag.card) = Assn.list pBornVerts ((B_bag \ X).sort (· ≤ ·)) by
      rw [hbp_full])
    sep_apply (show Assn.block (pBornVerts + (bornPre B_bag.card).length) (B - (bornPre B_bag.card).length) =
        Assn.block (pBornVerts + ((B_bag \ X).sort (· ≤ ·)).length) (B - ((B_bag \ X).sort (· ≤ ·)).length) by
      rw [hbp_full])
    sep_apply (show Assn.list pCodes (codePre B_bag.card) =
        Assn.list pCodes (((B_bag \ X).sort (· ≤ ·)).map fun v =>
          (codeVert (k := ℓ) (lv := lv) (le := 1) (colMap v) (vcol v)).1) by rw [hcp_full])
    sep_apply (show Assn.block (pCodes + (bornPre B_bag.card).length) (codesCap - (bornPre B_bag.card).length) =
        Assn.block (pCodes + ((B_bag \ X).sort (· ≤ ·)).length) (codesCap - ((B_bag \ X).sort (· ≤ ·)).length) by
      rw [hbp_full])
    sep_step -- return nBorn

/-- Appends edge codes for `J_eff` (leaf edges when `arity = 0`, all `HB.edges` when `arity ≥ 1`)
to `pCodes[nBorn .. nItems)` and returns `nItems`. -/
wram_def witFillEdges (arity, lenB, pEdges, pColBag, pIsX, B, pow3, lv, pCodes, nBorn) {
  edgeBase := pow3 + 1 + B * lv
  nItems := nBorn
  i := 0
  while i < lenB {
    j := i + 1
    while j < lenB {
      e := mem[pEdges + i * B + j]
      if 0 < e {
        ok := 1
        if arity == 0 {
          ix1 := mem[pIsX + i]
          if ix1 == 1 {
            ix2 := mem[pIsX + j]
            if ix2 == 1 {
              ok := 0
            }
          }
        }
        if ok == 1 {
          c1 := mem[pColBag + i]
          c2 := mem[pColBag + j]
          mem[pCodes + nItems] := edgeBase + c1 * B + c2
          nItems := nItems + 1
        }
      }
      j := j + 1
    }
    i := i + 1
  }
  return nItems
}

open Classical in
/-- Helper producing the upper-triangle edge-code list for rows `< i` plus row `i` columns `< j`. -/
noncomputable def edgeCodesRow (ℓ lv : ℕ) (HB : FinGraph) (X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1))
    (arity i j : ℕ) : List ℕ :=
  let bs := HB.verts.sort (· ≤ ·)
  (((List.range bs.length).drop (i + 1)).take (j - (i + 1))).filterMap fun col =>
    if h : i < bs.length ∧ col < bs.length then
      let u := bs[i]'h.1
      let v := bs[col]'h.2
      if HB.toSimpleGraph.Adj u v ∧ (arity = 0 → ¬ (u ∈ X ∧ v ∈ X)) then
        some (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1
      else none
    else none

noncomputable def edgeCodesPre (ℓ lv : ℕ) (HB : FinGraph) (X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1))
    (arity i : ℕ) : List ℕ :=
  (List.range i).flatMap fun r => edgeCodesRow ℓ lv HB X colMap arity r (HB.verts.card)

lemma edgeCodesRow_length_le (ℓ lv : ℕ) (HB : FinGraph) (X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1))
    (arity i j : ℕ) :
    (edgeCodesRow ℓ lv HB X colMap arity i j).length ≤ j - (i + 1) := by
  unfold edgeCodesRow
  exact le_trans (List.length_filterMap_le _ _) (by simp)

lemma edgeCodesPre_length_le (ℓ lv : ℕ) (HB : FinGraph) (X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1))
    (arity : ℕ) : ∀ i ≤ HB.verts.card,
    (edgeCodesPre ℓ lv HB X colMap arity i).length ≤ i * HB.verts.card := by
  intro i hi
  induction i with
  | zero => simp [edgeCodesPre]
  | succ i ih =>
    simp only [edgeCodesPre, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append]
    have h1 := ih (by wr_omega)
    have h2 := edgeCodesRow_length_le ℓ lv HB X colMap arity i HB.verts.card
    have h3 : HB.verts.card - (i + 1) ≤ HB.verts.card := Nat.sub_le _ _
    calc (edgeCodesPre ℓ lv HB X colMap arity i).length +
          (edgeCodesRow ℓ lv HB X colMap arity i HB.verts.card).length
        ≤ i * HB.verts.card + (HB.verts.card - (i + 1)) := Nat.add_le_add h1 h2
      _ ≤ i * HB.verts.card + HB.verts.card := Nat.add_le_add_left h3 _
      _ = (i + 1) * HB.verts.card := (Nat.succ_mul i HB.verts.card).symm

open Classical in
lemma edgeCodesPre_full_eq {ℓ lv : ℕ} {HB : FinGraph} {X : Finset ℕ}
    (hcan : HB.IsCanonical) (hXB : X ⊆ HB.verts) (colMap : ℕ → Fin (ℓ + 1)) (arity : ℕ) :
    edgeCodesPre ℓ lv HB X colMap arity HB.verts.card =
      (sortedEdgePairs (if arity = 0 then graphEdgesFinset (leafBG HB X) else HB.edges)).map
        fun p => (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap p.1) (colMap p.2) ⟨0, by wr_omega⟩).1 := by
  rw [sortedEdgePairs_eq_upperTri hcan hXB arity]
  unfold edgeCodesPre edgeCodesRow
  dsimp only
  simp only [List.map_flatMap, List.map_filterMap]
  have hrange : List.range (HB.verts.sort (· ≤ ·)).length = List.range HB.verts.card := by
    rw [Finset.length_sort]
  rw [hrange]
  congr 1; funext r
  have htake : ((List.range HB.verts.card).drop (r + 1)).take (HB.verts.card - (r + 1)) =
      (List.range HB.verts.card).drop (r + 1) := by
    rw [List.take_of_length_le]; simp
  rw [htake]
  congr 1; funext col
  by_cases hr : r < (HB.verts.sort (· ≤ ·)).length <;> by_cases hc : col < (HB.verts.sort (· ≤ ·)).length
  · have hiff : (arity = 0 → ¬ ((HB.verts.sort (· ≤ ·))[r]'hr ∈ X ∧
        (HB.verts.sort (· ≤ ·))[col]'hc ∈ X)) ↔
        (arity > 0 ∨ (HB.verts.sort (· ≤ ·))[r]'hr ∉ X ∨
        (HB.verts.sort (· ≤ ·))[col]'hc ∉ X) := by
      by_cases ha : arity = 0
      · subst ha; simp; tauto
      · have hpos : arity > 0 := Nat.pos_of_ne_zero ha
        simp [ha, hpos]
    simp only [hr, hc, and_self, ↓reduceDIte, hiff]
    split_ifs <;> rfl
  · simp only [hr, hc, and_false, ↓reduceDIte, Option.map_none]
  · simp only [hr, hc, false_and, ↓reduceDIte, Option.map_none]
  · simp only [hr, hc, and_false, ↓reduceDIte, Option.map_none]

structure WitFillEdgesIn where
  ℓ : ℕ
  numColors : ℕ
  arity : ℕ
  HB : FinGraph
  X : Finset ℕ
  colMap : ℕ → Fin (ℓ + 1)
  preCodes : List ℕ
  codesCap : ℕ

def witFillEdgesSpec (ws : ℕ) : Spec WitFillEdgesIn where
  pre := fun d args =>
    ⨆ (pEdges : ℕ) (pColBag : ℕ) (pIsX : ℕ) (pCodes : ℕ),
      let B := d.ℓ + 1
      let pow3 := 3 ^ B
      let lv := 2 ^ d.numColors
      ⌜args = [d.arity, d.HB.verts.card, pEdges, pColBag, pIsX, B, pow3, lv, pCodes, d.preCodes.length] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.HB.verts.card ≤ B ∧
        d.preCodes.length + B * B ≤ d.codesCap ∧ d.codesCap + 16 < 2 ^ ws ∧
        treeAlphabetSize d.ℓ lv 1 + 16 < 2 ^ ws⌝ *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pColBag ((d.HB.verts.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pIsX ((d.HB.verts.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.list pCodes d.preCodes *
      Assn.block (pCodes + d.preCodes.length) (d.codesCap - d.preCodes.length)
  post := fun d args o =>
    ⨆ (pEdges : ℕ) (pColBag : ℕ) (pIsX : ℕ) (pCodes : ℕ),
      let B := d.ℓ + 1
      let pow3 := 3 ^ B
      let lv := 2 ^ d.numColors
      let J_eff := if d.arity = 0 then graphEdgesFinset (leafBG d.HB d.X) else d.HB.edges
      let edgeCodes := (sortedEdgePairs J_eff).map fun p =>
        (codeEdge (k := d.ℓ) (lv := lv) (le := 1) (d.colMap p.1) (d.colMap p.2) ⟨0, by wr_omega⟩).1
      ⌜args = [d.arity, d.HB.verts.card, pEdges, pColBag, pIsX, B, pow3, lv, pCodes, d.preCodes.length] ∧
        o = (d.preCodes ++ edgeCodes).length⌝ *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pColBag ((d.HB.verts.sort (· ≤ ·)).map fun v => (d.colMap v).1) *
      Assn.list pIsX ((d.HB.verts.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0) *
      Assn.list pCodes (d.preCodes ++ edgeCodes) *
      Assn.block (pCodes + (d.preCodes ++ edgeCodes).length) (d.codesCap - (d.preCodes ++ edgeCodes).length)

private def ColRange (r col n : ℕ) : Prop := r + 1 ≤ col ∧ col ≤ n

open Classical in
set_option maxHeartbeats 1600000 in
theorem witFillEdges_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp_proc : prog.procs[f]? = some witFillEdges) :
    Meets ws prog f ((witFillEdgesSpec ws).withCost fun d _ =>
      180 * (d.ℓ + 1) * (d.ℓ + 1) + 80 * (d.ℓ + 1) + 80) := by
  sep_enter ⟨ℓ, numColors, arity, HB, X, colMap, preCodes, codesCap⟩ with hcan hXB hBcard hcap hcap_ws hsig_ws
  sep_apply (show Assn.block (pCodes + preCodes.length) (codesCap - preCodes.length) =
      ⨆ lCd : List ℕ, ⌜lCd.length = codesCap - preCodes.length⌝ * Assn.list (pCodes + preCodes.length) lCd from rfl)
  sep_words
  let B := ℓ + 1
  let pow3 := 3 ^ B
  let lv := 2 ^ numColors
  wr_set bs := HB.verts.sort (· ≤ ·)
  wr_set adjL := encodeClAdj B HB
  wr_set colL := bs.map fun v => (colMap v).1
  wr_set isXL := bs.map fun v => if v ∈ X then 1 else 0
  have hbs_len : bs.length = HB.verts.card := Finset.length_sort _
  have hadj_len : adjL.length = B * B := encodeClAdj_length B HB
  have hcol_len : colL.length = HB.verts.card := by simp [colL, hbs_len]
  have hisX_len : isXL.length = HB.verts.card := by simp [isXL, hbs_len]
  have hpE_end : pEdges + B * B ≤ 2 ^ ws := by
    have hpos : 0 < B * B := Nat.mul_pos (Nat.succ_pos ℓ) (Nat.succ_pos ℓ)
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < HB.verts.card → pColBag + HB.verts.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpI_end : 0 < HB.verts.card → pIsX + HB.verts.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpCd_end : pCodes + codesCap ≤ 2 ^ ws := by
    have hpos : 0 < codesCap - preCodes.length := by
      have : 0 < B * B := Nat.mul_pos (Nat.succ_pos ℓ) (Nat.succ_pos ℓ)
      have hcap' : preCodes.length + B * B ≤ codesCap := hcap
      wr_omega
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pCodes + preCodes.length) h)
  have hsig_def : treeAlphabetSize ℓ lv 1 = pow3 + 1 + B * lv + B * B := by
    unfold treeAlphabetSize pow3 B lv; ring
  have h16 : 16 < 2 ^ ws := by
    have := Nat.zero_le (treeAlphabetSize ℓ lv 1); wr_linarith
  have h1 : 1 < 2 ^ ws := by wr_omega
  have hEB_ws : pow3 + 1 + B * lv < 2 ^ ws := by
    have := Nat.zero_le (B * B); wr_linarith
  have hBlv_ws : B * lv < 2 ^ ws := by
    have := Nat.zero_le pow3; have := Nat.zero_le (B * B); wr_linarith
  have hp3_ws : pow3 + 1 < 2 ^ ws := by
    have := Nat.zero_le (B * lv); have := Nat.zero_le (B * B); wr_linarith
  have hcost_out : (175 * (B : ℤ) + 60) * ((HB.verts.card : ℤ) - (0 : ℕ)) + 40 ≤
      ((180 * (ℓ + 1) * (ℓ + 1) + 80 * (ℓ + 1) + 80 : ℕ) : ℤ) - 20 := by
    have h1' : (HB.verts.card : ℤ) ≤ (B : ℤ) := by exact_mod_cast hBcard
    have hBeq : (B : ℤ) = (ℓ : ℤ) + 1 := by simp [B]
    push_cast; wr_nlinarith
  have hpre0_len : (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity 0).length = preCodes.length := by
    simp [edgeCodesPre]
  sep_step -- edgeBase := pow3 + 1 + B * lv
  sep_step -- nItems := nBorn
  sep_step -- i := 0
  sep_apply (show Assn.list pCodes preCodes = Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity 0) by
    simp [edgeCodesPre])
  sep_apply (show Assn.block (pCodes + preCodes.length) (codesCap - preCodes.length) =
      Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity 0).length)
        (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity 0).length) by
    simp [edgeCodesPre])
  sep_while (fun st1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let r := st1.1
    let cur := preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r
    (⟨[arity, HB.verts.card, pEdges, pColBag, pIsX, B, pow3, lv, pCodes, preCodes.length,
        pow3 + 1 + B * lv, cur.length, r, st1.2.1, st1.2.2.1, st1.2.2.2.1,
        st1.2.2.2.2.1, st1.2.2.2.2.2.1, st1.2.2.2.2.2.2.1, st1.2.2.2.2.2.2.2],
      r ≤ HB.verts.card,
      (175 * B + 60) * (HB.verts.card - r) + 40,
      [Assn.list pEdges adjL, Assn.list pColBag colL, Assn.list pIsX isXL,
       Assn.list pCodes cur, Assn.block (pCodes + cur.length) (codesCap - cur.length)]⟩ : SInv))
    (fun st1 => HB.verts.card - st1.1)
    from (0, 0, 0, 0, 0, 0, 0, 0) with st1
  · rcases st1 with ⟨r, _, e0, ok0, ix10, ix20, c10, c20⟩
    dsimp only at hinv hcond ⊢
    have hr_lt : r < HB.verts.card := by wr_omega
    have hr_bs : r < bs.length := by rw [hbs_len]; exact hr_lt
    have hstep_out : ((175 * (B : ℤ) + 60) * ((HB.verts.card : ℤ) - (r : ℤ))) -
        ((175 * (B : ℤ) + 60) * ((HB.verts.card : ℤ) - ((r : ℤ) + 1))) =
        175 * (B : ℤ) + 60 := by ring
    have hstep_out' : ((175 * (B : ℤ) + 60) * ((HB.verts.card : ℤ) - (r : ℤ))) -
        ((175 * (B : ℤ) + 60) * ((HB.verts.card : ℤ) - ((r + 1 : ℕ) : ℤ))) =
        175 * (B : ℤ) + 60 := by push_cast; ring
    have hpre_le : (edgeCodesPre ℓ lv HB X colMap arity r).length ≤ r * HB.verts.card :=
      edgeCodesPre_length_le ℓ lv HB X colMap arity r hinv
    have hrow0 : edgeCodesRow ℓ lv HB X colMap arity r (r + 1) = [] := by
      simp [edgeCodesRow]
    have hcost_in : 175 * ((HB.verts.card : ℤ) - ((r + 1 : ℕ) : ℤ)) + 20 ≤ 175 * (B : ℤ) + 25 := by
      have h1' : (HB.verts.card : ℤ) ≤ (B : ℤ) := by exact_mod_cast hBcard
      wr_omega
    have hcol0 : ColRange r (r + 1) HB.verts.card := ⟨le_rfl, hr_lt⟩
    sep_step -- j := i + 1
    sep_apply (show Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r) =
        Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
          edgeCodesRow ℓ lv HB X colMap arity r (r + 1)) by simp [hrow0])
    sep_apply (show Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r).length)
          (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r).length) =
        Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
            edgeCodesRow ℓ lv HB X colMap arity r (r + 1)).length)
          (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
            edgeCodesRow ℓ lv HB X colMap arity r (r + 1)).length) by simp [hrow0])
    sep_while (fun st2 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      let col := st2.1
      let cur := preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
        edgeCodesRow ℓ lv HB X colMap arity r col
      (⟨[arity, HB.verts.card, pEdges, pColBag, pIsX, B, pow3, lv, pCodes, preCodes.length,
          pow3 + 1 + B * lv, cur.length, r, col, st2.2.1, st2.2.2.1,
          st2.2.2.2.1, st2.2.2.2.2.1, st2.2.2.2.2.2.1, st2.2.2.2.2.2.2],
        ColRange r col HB.verts.card,
        175 * (HB.verts.card - col) + (175 * B + 60) * (HB.verts.card - (r + 1)) + 60,
        [Assn.list pEdges adjL, Assn.list pColBag colL, Assn.list pIsX isXL,
         Assn.list pCodes cur, Assn.block (pCodes + cur.length) (codesCap - cur.length)]⟩ : SInv))
      (fun st2 => HB.verts.card - st2.1)
      from (r + 1, e0, ok0, ix10, ix20, c10, c20) with st2
    · rcases st2 with ⟨col, _, _, _, _, _, _⟩
      dsimp only at hinv_1 hcond_1 ⊢
      obtain ⟨hcol_lo, hcol_hi⟩ := hinv_1
      have hcol_lt : col < HB.verts.card := by wr_omega
      have hcol_next : ColRange r (col + 1) HB.verts.card := ⟨by wr_omega, by wr_omega⟩
      have hcol_bs : col < bs.length := by rw [hbs_len]; exact hcol_lt
      wr_set u := bs[r]'hr_bs
      wr_set v := bs[col]'hcol_bs
      have hrow_le : (edgeCodesRow ℓ lv HB X colMap arity r col).length ≤ col - (r + 1) :=
        edgeCodesRow_length_le ℓ lv HB X colMap arity r col
      have hlen_lt_cap : (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
          edgeCodesRow ℓ lv HB X colMap arity r col).length < codesCap := by
        simp only [List.length_append]
        have h1' : r * HB.verts.card + (col - (r + 1)) < B * B := by
          have hrb : r * HB.verts.card ≤ r * B := Nat.mul_le_mul_left r hBcard
          have h2' : (r + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
          have h3' : r * B + B = (r + 1) * B := (Nat.succ_mul r B).symm
          have h4' : col - (r + 1) < B := by wr_omega
          wr_omega
        have hcap' : preCodes.length + B * B ≤ codesCap := hcap
        wr_omega
      have hrB_lt : r * B + col < B * B := by
        have h1' : (r + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
        rw [Nat.succ_mul] at h1'; wr_omega
      have hrB_ws : r * B < 2 ^ ws :=
        lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right _ _) hrB_lt)
          (le_trans (Nat.le_add_left _ _) hpE_end)
      have hget_adj : adjL[r * B + col]'(by rw [hadj_len]; exact hrB_lt) =
          if HB.toSimpleGraph.Adj u v then 1 else 0 := by
        rw [← List.getD_eq_getElem _ 0 (by rw [hadj_len]; exact hrB_lt)]
        have h := encodeClAdj_getD_lt hBcard hr_lt hcol_lt
        rw [List.getD_eq_getElem _ _ hr_bs, List.getD_eq_getElem _ _ hcol_bs] at h
        exact h
      have hrow_step : edgeCodesRow ℓ lv HB X colMap arity r (col + 1) =
          edgeCodesRow ℓ lv HB X colMap arity r col ++
            (if HB.toSimpleGraph.Adj u v ∧ (arity = 0 → ¬ (u ∈ X ∧ v ∈ X)) then
              [(codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1]
            else []) := by
        unfold edgeCodesRow
        dsimp only
        have htake : ((List.range bs.length).drop (r + 1)).take (col + 1 - (r + 1)) =
            ((List.range bs.length).drop (r + 1)).take (col - (r + 1)) ++ [col] := by
          have hidx_drop : col - (r + 1) < ((List.range bs.length).drop (r + 1)).length := by
            simp [hbs_len]; wr_omega
          rw [show col + 1 - (r + 1) = (col - (r + 1)) + 1 by wr_omega,
            List.take_succ_eq_append_getElem hidx_drop]
          congr 1; simp [show r + 1 + (col - (r + 1)) = col by wr_omega]
        rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        congr 1
        have hrc : r < (HB.verts.sort (· ≤ ·)).length ∧ col < (HB.verts.sort (· ≤ ·)).length := ⟨hr_bs, hcol_bs⟩
        simp only [hrc, and_self, ↓reduceDIte]
        exact (fun (P : Prop) [Decidable P] (a : ℕ) => by split_ifs <;> rfl)
          (HB.toSimpleGraph.Adj u v ∧ (arity = 0 → ¬ (u ∈ X ∧ v ∈ X)))
          (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1
      have hix1_eq : isXL[r]'(by rw [hisX_len]; exact hr_lt) = if u ∈ X then 1 else 0 := by simp [isXL, u]
      have hix2_eq : isXL[col]'(by rw [hisX_len]; exact hcol_lt) = if v ∈ X then 1 else 0 := by simp [isXL, v]
      have hc1_eq : colL[r]'(by rw [hcol_len]; exact hr_lt) = (colMap u).1 := by simp [colL, u]
      have hc2_eq : colL[col]'(by rw [hcol_len]; exact hcol_lt) = (colMap v).1 := by simp [colL, v]
      have hce_lt : (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1 <
          treeAlphabetSize ℓ lv 1 :=
        (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).2
      have hce_val : pow3 + 1 + B * lv + (colMap u).1 * B + (colMap v).1 =
          (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1 := by
        simp [codeEdge, pow3, B, lv]; ring
      have hws_eb2 : pow3 + 1 + B * lv + (colMap u).1 * B + (colMap v).1 < 2 ^ ws := by
        rw [hce_val]; exact lt_trans hce_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hsig_ws)
      have hws_eb1 : pow3 + 1 + B * lv + (colMap u).1 * B < 2 ^ ws :=
        lt_of_le_of_lt (Nat.le_add_right _ _) hws_eb2
      have hws_c1B : (colMap u).1 * B < 2 ^ ws :=
        lt_of_le_of_lt (Nat.le_add_left _ _) hws_eb1
      have hws_eb2' : pow3 + 1 + B * lv + colL[r]'(by rw [hcol_len]; exact hr_lt) * B +
          colL[col]'(by rw [hcol_len]; exact hcol_lt) < 2 ^ ws := by rw [hc1_eq, hc2_eq]; exact hws_eb2
      have hws_eb1' : pow3 + 1 + B * lv + colL[r]'(by rw [hcol_len]; exact hr_lt) * B < 2 ^ ws := by
        rw [hc1_eq]; exact hws_eb1
      have hws_c1B' : colL[r]'(by rw [hcol_len]; exact hr_lt) * B < 2 ^ ws := by
        rw [hc1_eq]; exact hws_c1B
      wr_set cur := preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
        edgeCodesRow ℓ lv HB X colMap arity r col
      sep_step -- e := mem[pEdges + i * B + j]
      sep_step -- if 0 < e
      · have hedge : HB.toSimpleGraph.Adj u v := by
          by_contra hnot; rw [he, hget_adj, ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hcond_2; wr_omega
        sep_step; sep_step -- seq_assoc, ok := 1
        sep_step; sep_step -- seq_assoc, if arity == 0
        · subst hcond_3 -- arity = 0
          sep_step; sep_step -- seq_assoc, ix1 := mem[pIsX + i]
          sep_step -- if ix1 == 1
          · have huX : u ∈ X := by
              by_contra hnot
              try rw [hix1] at hcond_3
              rw [hix1_eq, ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hcond_3; wr_omega
            sep_step; sep_step -- seq_assoc, ix2 := mem[pIsX + j]
            sep_step -- if ix2 == 1
            · have hvX : v ∈ X := by
                by_contra hnot
                try rw [hix2] at hcond_4
                rw [hix2_eq, ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hcond_4; wr_omega
              have hcur_next : preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                  edgeCodesRow ℓ lv HB X colMap 0 r (col + 1) = cur := by
                simp only [cur, hrow_step, hedge, huX, hvX, and_self, not_true_eq_false,
                  imp_false, and_false, ↓reduceIte, List.append_nil]
              have hcur_len_eq : cur.length = (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                  edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length :=
                congrArg List.length hcur_next.symm
              sep_step -- ok := 0
              sep_step; sep_step -- if ok == 1 (false), skip
              sep_apply (show Assn.list pCodes cur =
                  Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                    edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)) by rw [hcur_next])
              sep_apply (show Assn.block (pCodes + cur.length) (codesCap - cur.length) =
                  Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                      edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length)
                    (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                      edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length) by rw [hcur_next])
              sep_step -- j := j + 1
            · have hvX : v ∉ X := by
                intro hmem
                try rw [hix2] at hcond_4
                rw [hix2_eq, ite_eq_left_iff.mpr (fun h => absurd hmem h)] at hcond_4; wr_omega
              have hcond_edge : HB.toSimpleGraph.Adj u v ∧ (0 = 0 → ¬ (u ∈ X ∧ v ∈ X)) :=
                ⟨hedge, fun _ ⟨_, h⟩ => hvX h⟩
              have hcur_next : preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                  edgeCodesRow ℓ lv HB X colMap 0 r (col + 1) =
                  cur ++ [(codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1] := by
                rw [hrow_step, ite_eq_left_iff.mpr (fun h => absurd hcond_edge h)]; simp only [cur, List.append_assoc]
              have hsplit : Assn.block (pCodes + cur.length) (codesCap - cur.length) =
                  Assn.block (pCodes + cur.length) 1 *
                  Assn.block (pCodes + (cur.length + 1)) (codesCap - (cur.length + 1)) := by
                conv_rhs => rw [show pCodes + (cur.length + 1) = pCodes + cur.length + 1 by wr_omega, ← Assn.block_add]
                congr 1; wr_omega
              sep_apply hsplit; sep_apply (block_one_pts_wl2 (pCodes + cur.length))
              sep_step -- skip (ix2 != 1)
              sep_step -- if ok == 1 (true)
              sep_step; sep_step -- seq_assoc, c1 := mem[pColBag + i]
              sep_step; sep_step -- seq_assoc, c2 := mem[pColBag + j]
              sep_step; sep_step -- seq_assoc, mem[pCodes + nItems] := ...
              sep_step -- nItems := nItems + 1
              have hni : nItems = (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                  edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length := by
                rw [hnItems, hcur_next]; simp
              subst hni
              sep_apply (show Assn.list pCodes cur *
                    ((pCodes + cur.length) ↦ (pow3 + 1 + B * lv + colL[r]'(by rw [hcol_len]; exact hr_lt) * B +
                      colL[col]'(by rw [hcol_len]; exact hcol_lt))) =
                  Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                    edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)) by
                rw [hc1_eq, hc2_eq, hce_val, hcur_next, Assn.list_append (l₁ := cur), Assn.list_cons, Assn.list_nil, mul_one])
              sep_apply (show Assn.block (pCodes + (cur.length + 1)) (codesCap - (cur.length + 1)) =
                  Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                      edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length)
                    (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                      edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length) by rw [hcur_next]; simp)
              sep_step -- j := j + 1
          · have huX : u ∉ X := by
              intro hmem
              try rw [hix1] at hcond_3
              rw [hix1_eq, ite_eq_left_iff.mpr (fun h => absurd hmem h)] at hcond_3; wr_omega
            have hcond_edge : HB.toSimpleGraph.Adj u v ∧ (0 = 0 → ¬ (u ∈ X ∧ v ∈ X)) :=
              ⟨hedge, fun _ ⟨h, _⟩ => huX h⟩
            have hcur_next : preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                edgeCodesRow ℓ lv HB X colMap 0 r (col + 1) =
                cur ++ [(codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1] := by
              rw [hrow_step, ite_eq_left_iff.mpr (fun h => absurd hcond_edge h)]; simp only [cur, List.append_assoc]
            have hsplit : Assn.block (pCodes + cur.length) (codesCap - cur.length) =
                Assn.block (pCodes + cur.length) 1 *
                Assn.block (pCodes + (cur.length + 1)) (codesCap - (cur.length + 1)) := by
              conv_rhs => rw [show pCodes + (cur.length + 1) = pCodes + cur.length + 1 by wr_omega, ← Assn.block_add]
              congr 1; wr_omega
            sep_apply hsplit; sep_apply (block_one_pts_wl2 (pCodes + cur.length))
            sep_step -- skip (ix1 != 1)
            sep_step -- if ok == 1 (true)
            sep_step; sep_step -- seq_assoc, c1
            sep_step; sep_step -- seq_assoc, c2
            sep_step; sep_step -- seq_assoc, store
            sep_step -- nItems := nItems + 1
            have hni : nItems = (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length := by
              rw [hnItems, hcur_next]; simp
            subst hni
            sep_apply (show Assn.list pCodes cur *
                  ((pCodes + cur.length) ↦ (pow3 + 1 + B * lv + colL[r]'(by rw [hcol_len]; exact hr_lt) * B +
                    colL[col]'(by rw [hcol_len]; exact hcol_lt))) =
                Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                  edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)) by
              rw [hc1_eq, hc2_eq, hce_val, hcur_next, Assn.list_append (l₁ := cur), Assn.list_cons, Assn.list_nil, mul_one])
            sep_apply (show Assn.block (pCodes + (cur.length + 1)) (codesCap - (cur.length + 1)) =
                Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                    edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length)
                  (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap 0 r ++
                    edgeCodesRow ℓ lv HB X colMap 0 r (col + 1)).length) by rw [hcur_next]; simp)
            sep_step -- j := j + 1
        · have hcond_edge : HB.toSimpleGraph.Adj u v ∧ (arity = 0 → ¬ (u ∈ X ∧ v ∈ X)) :=
            ⟨hedge, fun h0 => absurd h0 hcond_3⟩
          have hcur_next : preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
              edgeCodesRow ℓ lv HB X colMap arity r (col + 1) =
              cur ++ [(codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap u) (colMap v) ⟨0, by wr_omega⟩).1] := by
            rw [hrow_step, ite_eq_left_iff.mpr (fun h => absurd hcond_edge h)]; simp only [cur, List.append_assoc]
          have hsplit : Assn.block (pCodes + cur.length) (codesCap - cur.length) =
              Assn.block (pCodes + cur.length) 1 *
              Assn.block (pCodes + (cur.length + 1)) (codesCap - (cur.length + 1)) := by
            conv_rhs => rw [show pCodes + (cur.length + 1) = pCodes + cur.length + 1 by wr_omega, ← Assn.block_add]
            congr 1; wr_omega
          sep_apply hsplit; sep_apply (block_one_pts_wl2 (pCodes + cur.length))
          sep_step -- skip (arity != 0)
          sep_step -- if ok == 1 (true)
          sep_step; sep_step -- seq_assoc, c1
          sep_step; sep_step -- seq_assoc, c2
          sep_step; sep_step -- seq_assoc, store
          sep_step -- nItems := nItems + 1
          have hni : nItems = (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
              edgeCodesRow ℓ lv HB X colMap arity r (col + 1)).length := by
            rw [hnItems, hcur_next]; simp
          subst hni
          sep_apply (show Assn.list pCodes cur *
                ((pCodes + cur.length) ↦ (pow3 + 1 + B * lv + colL[r]'(by rw [hcol_len]; exact hr_lt) * B +
                  colL[col]'(by rw [hcol_len]; exact hcol_lt))) =
              Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
                edgeCodesRow ℓ lv HB X colMap arity r (col + 1)) by
            rw [hc1_eq, hc2_eq, hce_val, hcur_next, Assn.list_append (l₁ := cur), Assn.list_cons, Assn.list_nil, mul_one])
          sep_apply (show Assn.block (pCodes + (cur.length + 1)) (codesCap - (cur.length + 1)) =
              Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
                  edgeCodesRow ℓ lv HB X colMap arity r (col + 1)).length)
                (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
                  edgeCodesRow ℓ lv HB X colMap arity r (col + 1)).length) by rw [hcur_next]; simp)
          sep_step -- j := j + 1
      · have hnotedge : ¬ HB.toSimpleGraph.Adj u v := by
          intro hmem; rw [he, hget_adj, ite_eq_left_iff.mpr (fun h => absurd hmem h)] at hcond_2; wr_omega
        have hcur_next : preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
            edgeCodesRow ℓ lv HB X colMap arity r (col + 1) = cur := by
          simp only [cur, hrow_step, hnotedge, false_and, ↓reduceIte, List.append_nil]
        have hcur_len_eq : cur.length = (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
            edgeCodesRow ℓ lv HB X colMap arity r (col + 1)).length :=
          congrArg List.length hcur_next.symm
        sep_step -- skip (e == 0)
        sep_apply (show Assn.list pCodes cur =
            Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
              edgeCodesRow ℓ lv HB X colMap arity r (col + 1)) by rw [hcur_next])
        sep_apply (show Assn.block (pCodes + cur.length) (codesCap - cur.length) =
            Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
                edgeCodesRow ℓ lv HB X colMap arity r (col + 1)).length)
              (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
                edgeCodesRow ℓ lv HB X colMap arity r (col + 1)).length) by rw [hcur_next])
        sep_step -- j := j + 1
    · rcases st2 with ⟨col, _, _, _, _, _, _⟩
      dsimp only at hinv_1 hcond_1 ⊢
      obtain ⟨hcol_lo, hcol_hi⟩ := hinv_1
      have hcol_eq : col = HB.verts.card := by wr_omega
      subst hcol_eq
      have hpre_succ : preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
          edgeCodesRow ℓ lv HB X colMap arity r HB.verts.card =
          preCodes ++ edgeCodesPre ℓ lv HB X colMap arity (r + 1) := by
        simp [edgeCodesPre, List.range_succ, List.flatMap_append, List.append_assoc]
      sep_apply (show Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
            edgeCodesRow ℓ lv HB X colMap arity r HB.verts.card) =
          Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity (r + 1)) by rw [hpre_succ])
      sep_apply (show Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
              edgeCodesRow ℓ lv HB X colMap arity r HB.verts.card).length)
            (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity r ++
              edgeCodesRow ℓ lv HB X colMap arity r HB.verts.card).length) =
          Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity (r + 1)).length)
            (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity (r + 1)).length) by rw [hpre_succ])
      sep_step -- i := i + 1
  · rcases st1 with ⟨r, _, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hr_eq : r = HB.verts.card := by wr_omega
    subst hr_eq
    have hfull := edgeCodesPre_full_eq (lv := lv) hcan hXB colMap arity
    sep_apply (show Assn.list pCodes (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity HB.verts.card) =
        Assn.list pCodes (preCodes ++ (sortedEdgePairs (if arity = 0 then graphEdgesFinset (leafBG HB X) else HB.edges)).map
          fun p => (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap p.1) (colMap p.2) ⟨0, by wr_omega⟩).1) by
      rw [hfull])
    sep_apply (show Assn.block (pCodes + (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity HB.verts.card).length)
          (codesCap - (preCodes ++ edgeCodesPre ℓ lv HB X colMap arity HB.verts.card).length) =
        Assn.block (pCodes + (preCodes ++ (sortedEdgePairs (if arity = 0 then graphEdgesFinset (leafBG HB X) else HB.edges)).map
            fun p => (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap p.1) (colMap p.2) ⟨0, by wr_omega⟩).1).length)
          (codesCap - (preCodes ++ (sortedEdgePairs (if arity = 0 then graphEdgesFinset (leafBG HB X) else HB.edges)).map
            fun p => (codeEdge (k := ℓ) (lv := lv) (le := 1) (colMap p.1) (colMap p.2) ⟨0, by wr_omega⟩).1).length) by
      rw [hfull])
    sep_step -- return nItems

end WramWitFillChain

end MinorDecomp.Dyn
