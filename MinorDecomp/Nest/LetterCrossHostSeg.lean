module

public import MinorDecomp.Nest.LetterCrossHostFarMap
import MinorDecomp.Wram.FastArithHook

/-!
# Segment and rotation combinatorics for the crosscap host (Lemma 10.7)

Pure list lemmas for `letterSeg`, chord-plus-segment reversal (`chord_seg_reverse`,
`chord_fwd_seg_reverse`), and cyclic index rotation (`idxOf_rotate_eq`, `letterSteps_of_rotate`,
`arcLabs_rotate`), used by `LetterCrossHostGeom.lean` to match the three faces of
`crosscapBandSkeleton_full`.
-/

namespace MinorDecomp

@[expose] public section

theorem letterSeg_self (bank : List ℕ) (p : ℕ) : letterSeg bank p p = [] := by
  simp [letterSeg]

theorem letterSeg_of_le {bank : List ℕ} {p q : ℕ} (h : bank.idxOf p ≤ bank.idxOf q) :
    letterSeg bank p q = (bank.drop (bank.idxOf p)).take (bank.idxOf q - bank.idxOf p) := by
  unfold letterSeg; exact ite_eq_left h

theorem letterSeg_of_gt {bank : List ℕ} {p q : ℕ} (h : bank.idxOf q < bank.idxOf p) :
    letterSeg bank p q =
      ((bank.drop (bank.idxOf q + 1)).take (bank.idxOf p - bank.idxOf q)).reverse := by
  unfold letterSeg; exact ite_eq_right (Nat.not_le.mpr h)

/-- `letterSeg` on `[a] ++ inner ++ [b]` agrees with `letterSeg` on `inner` for elements of `inner`. -/
theorem letterSeg_pad {a b : ℕ} {inner : List ℕ} (hnd : ([a] ++ inner ++ [b]).Nodup)
    {p q : ℕ} (hp : p ∈ inner) (hq : q ∈ inner) :
    letterSeg ([a] ++ inner ++ [b]) p q = letterSeg inner p q := by
  have hcons : [a] ++ inner ++ [b] = a :: (inner ++ [b]) := by simp
  have ha_not : a ∉ inner := by
    rw [hcons, List.nodup_cons, List.mem_append] at hnd
    exact fun h => hnd.1 (Or.inl h)
  have hidx : ∀ u ∈ inner, ([a] ++ inner ++ [b]).idxOf u = inner.idxOf u + 1 := fun u hu => by
    have hne : a ≠ u := fun h => ha_not (h ▸ hu)
    rw [hcons, List.idxOf_cons_ne _ hne, List.idxOf_append_of_mem hu]
  have hdrop : ∀ k n, k ≤ inner.length → k + n ≤ inner.length →
      (([a] ++ inner ++ [b]).drop (k + 1)).take n = (inner.drop k).take n := fun k n hk hkn => by
    rw [hcons, List.drop_succ_cons, List.drop_append_of_le_length hk,
      List.take_append_of_le_length (by simp; wr_omega)]
  have hltp : inner.idxOf p < inner.length := List.idxOf_lt_length_of_mem hp
  have hltq : inner.idxOf q < inner.length := List.idxOf_lt_length_of_mem hq
  rw [letterSeg, letterSeg, hidx p hp, hidx q hq]
  by_cases h : inner.idxOf p ≤ inner.idxOf q
  · have h' : inner.idxOf p + 1 ≤ inner.idxOf q + 1 := by wr_omega
    rw [ite_eq_left h', ite_eq_left h, show inner.idxOf q + 1 - (inner.idxOf p + 1) =
      inner.idxOf q - inner.idxOf p by wr_omega]
    exact hdrop _ _ (by wr_omega) (by wr_omega)
  · have h' : ¬ (inner.idxOf p + 1 ≤ inner.idxOf q + 1) := by wr_omega
    rw [ite_eq_right h', ite_eq_right h, show inner.idxOf p + 1 - (inner.idxOf q + 1) =
      inner.idxOf p - inner.idxOf q by wr_omega]
    congr 1
    exact hdrop _ _ (by wr_omega) (by wr_omega)

/-- Reversing `letterSeg bank p q ++ [q]` gives `letterSeg bank q p ++ [p]`. -/
theorem letterSeg_append_reverse {bank : List ℕ} (_hnd : bank.Nodup) {p q : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) :
    (letterSeg bank p q ++ [q]).reverse = letterSeg bank q p ++ [p] := by
  have hltp : bank.idxOf p < bank.length := List.idxOf_lt_length_of_mem hp
  have hltq : bank.idxOf q < bank.length := List.idxOf_lt_length_of_mem hq
  have hgetp : bank[bank.idxOf p]'hltp = p := List.getElem_idxOf hltp
  have hgetq : bank[bank.idxOf q]'hltq = q := List.getElem_idxOf hltq
  rcases lt_trichotomy (bank.idxOf p) (bank.idxOf q) with hlt | heq | hgt
  · rw [letterSeg_of_le (le_of_lt hlt), letterSeg_of_gt hlt]
    apply List.ext_getElem
    · simp; wr_omega
    · intro k hk1 hk2
      simp only [List.length_reverse, List.length_append, List.length_take, List.length_drop,
        List.length_singleton] at hk1
      have hk : k ≤ bank.idxOf q - bank.idxOf p := by wr_omega
      rw [List.getElem_reverse]
      by_cases hk0 : k = 0
      · subst hk0
        rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; wr_omega),
          List.getElem_reverse]
        simp only [List.length_take, List.length_drop, List.getElem_singleton, List.getElem_take,
          List.getElem_drop]
        refine hgetq.symm.trans ?_
        congr 1; wr_omega
      by_cases hkl : k = bank.idxOf q - bank.idxOf p
      · subst hkl
        rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
        simp only [List.getElem_take, List.getElem_drop, List.getElem_singleton]
        refine (?_ : _ = bank[bank.idxOf p]'hltp).trans hgetp
        congr 1; simp only [List.length_append, List.length_take, List.length_drop,
          List.length_singleton]; wr_omega
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
          List.getElem_reverse]
        simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
        congr 1; simp only [List.length_append, List.length_take, List.length_drop,
          List.length_singleton]; wr_omega
  · have hpq : p = q := by rw [← hgetp, ← hgetq]; congr 1
    subst hpq; simp [letterSeg_self]
  · rw [letterSeg_of_gt hgt, letterSeg_of_le (le_of_lt hgt)]
    apply List.ext_getElem
    · simp; wr_omega
    · intro k hk1 hk2
      simp only [List.length_reverse, List.length_append, List.length_take, List.length_drop,
        List.length_singleton] at hk1
      have hk : k ≤ bank.idxOf p - bank.idxOf q := by wr_omega
      rw [List.getElem_reverse]
      by_cases hk0 : k = 0
      · subst hk0
        rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; wr_omega)]
        simp only [List.getElem_singleton, List.getElem_take, List.getElem_drop, Nat.add_zero]
        exact hgetq.symm
      by_cases hkl : k = bank.idxOf p - bank.idxOf q
      · subst hkl
        rw [List.getElem_append_left (by simp; wr_omega), List.getElem_reverse,
          List.getElem_append_right (by simp)]
        simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop,
          List.getElem_singleton]
        refine (?_ : _ = bank[bank.idxOf p]'hltp).trans hgetp
        congr 1; simp only [List.length_append, List.length_reverse, List.length_take,
          List.length_drop, List.length_singleton]; wr_omega
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_reverse,
          List.getElem_append_left (by simp; wr_omega)]
        simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
        congr 1; simp only [List.length_append, List.length_reverse, List.length_take,
          List.length_drop, List.length_singleton]; wr_omega

/-- Concatenating two consecutive forward segments of `letterSeg`. -/
theorem letterSeg_append_le {bank : List ℕ} {p r q : ℕ}
    (h1 : bank.idxOf p ≤ bank.idxOf r) (h2 : bank.idxOf r ≤ bank.idxOf q)
    (hq : q ∈ bank) :
    letterSeg bank p r ++ letterSeg bank r q = letterSeg bank p q := by
  have hltq : bank.idxOf q < bank.length := List.idxOf_lt_length_of_mem hq
  rw [letterSeg_of_le h1, letterSeg_of_le h2, letterSeg_of_le (h1.trans h2)]
  apply List.ext_getElem
  · simp; wr_omega
  · intro k hk1 hk2
    by_cases h : k < bank.idxOf r - bank.idxOf p
    · rw [List.getElem_append_left (by simp; wr_omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega

/-- Concatenating two consecutive backward segments of `letterSeg`. -/
theorem letterSeg_append_ge {bank : List ℕ} {p r q : ℕ}
    (h1 : bank.idxOf q ≤ bank.idxOf r) (h2 : bank.idxOf r ≤ bank.idxOf p)
    (hp : p ∈ bank) :
    letterSeg bank p r ++ letterSeg bank r q = letterSeg bank p q := by
  rcases eq_or_lt_of_le h1 with e1 | h1'
  · have hrq : letterSeg bank r q = [] := by rw [letterSeg_of_le (le_of_eq e1.symm)]; simp [e1]
    rw [hrq, List.append_nil]
    unfold letterSeg; simp only [e1]
  rcases eq_or_lt_of_le h2 with e2 | h2'
  · have hpr : letterSeg bank p r = [] := by rw [letterSeg_of_le (le_of_eq e2.symm)]; simp [e2]
    rw [hpr, List.nil_append]
    unfold letterSeg; simp only [e2]
  have hltp : bank.idxOf p < bank.length := List.idxOf_lt_length_of_mem hp
  rw [letterSeg_of_gt h2', letterSeg_of_gt h1', letterSeg_of_gt (h1'.trans h2')]
  rw [← List.reverse_append]
  congr 1
  apply List.ext_getElem
  · simp; wr_omega
  · intro k hk1 hk2
    by_cases h : k < bank.idxOf r - bank.idxOf q
    · rw [List.getElem_append_left (by simp; wr_omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega

/-- First element of a non-empty `letterSeg`. -/
theorem letterSeg_cons {bank : List ℕ} {p q : ℕ} (hp : p ∈ bank) (hq : q ∈ bank)
    (hne : bank.idxOf p ≠ bank.idxOf q) :
    ∃ tl, letterSeg bank p q = p :: tl := by
  have hltp : bank.idxOf p < bank.length := List.idxOf_lt_length_of_mem hp
  have hltq : bank.idxOf q < bank.length := List.idxOf_lt_length_of_mem hq
  have hgetp : bank[bank.idxOf p]'hltp = p := List.getElem_idxOf hltp
  have hpos : 0 < (letterSeg bank p q).length := by
    unfold letterSeg; split_ifs <;> simp <;> wr_omega
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, heq⟩
  refine ⟨tl, ?_⟩
  have h0 : (letterSeg bank p q)[0]'hpos = p := by
    unfold letterSeg
    split_ifs with h
    · simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]; exact hgetp
    · simp only [List.getElem_reverse, List.length_take, List.length_drop, List.getElem_take,
        List.getElem_drop]
      refine (?_ : bank[_] = bank[bank.idxOf p]'hltp).trans hgetp
      congr 1; wr_omega
  simp only [heq, List.getElem_cons_zero] at h0
  rw [h0] at heq; exact heq

/-- Membership in `letterSeg bank p q` characterized by `bank.idxOf`. -/
theorem mem_letterSeg_iff {bank : List ℕ} (hnd : bank.Nodup) {p q v : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) :
    v ∈ letterSeg bank p q ↔
      v ∈ bank ∧
        ((bank.idxOf p ≤ bank.idxOf q ∧ bank.idxOf p ≤ bank.idxOf v ∧ bank.idxOf v < bank.idxOf q) ∨
         (bank.idxOf q < bank.idxOf p ∧ bank.idxOf q < bank.idxOf v ∧ bank.idxOf v ≤ bank.idxOf p)) := by
  have hltp : bank.idxOf p < bank.length := List.idxOf_lt_length_of_mem hp
  have hltq : bank.idxOf q < bank.length := List.idxOf_lt_length_of_mem hq
  by_cases h : bank.idxOf p ≤ bank.idxOf q
  · rw [letterSeg_of_le h]
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < bank.idxOf q - bank.idxOf p := by simp at hk; wr_omega
      simp only [List.getElem_take, List.getElem_drop]
      have hmem : bank[bank.idxOf p + k]'(by wr_omega) ∈ bank := List.getElem_mem _
      refine ⟨hmem, Or.inl ⟨h, ?_⟩⟩
      rw [hnd.idxOf_getElem]; wr_omega
    · rintro ⟨hv, ⟨_, h1, h2⟩ | ⟨hgt, _⟩⟩
      · have hltv : bank.idxOf v < bank.length := List.idxOf_lt_length_of_mem hv
        refine List.mem_iff_getElem.mpr ⟨bank.idxOf v - bank.idxOf p, by simp; wr_omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop]
        refine (?_ : bank[_] = bank[bank.idxOf v]'hltv).trans (List.getElem_idxOf hltv)
        congr 1; wr_omega
      · wr_omega
  · have hgt : bank.idxOf q < bank.idxOf p := Nat.lt_of_not_le h
    rw [letterSeg_of_gt hgt, List.mem_reverse]
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < bank.idxOf p - bank.idxOf q := by simp at hk; wr_omega
      simp only [List.getElem_take, List.getElem_drop]
      have hmem : bank[bank.idxOf q + 1 + k]'(by wr_omega) ∈ bank := List.getElem_mem _
      refine ⟨hmem, Or.inr ⟨hgt, ?_⟩⟩
      rw [hnd.idxOf_getElem]; wr_omega
    · rintro ⟨hv, ⟨hle, _⟩ | ⟨_, h1, h2⟩⟩
      · wr_omega
      · have hltv : bank.idxOf v < bank.length := List.idxOf_lt_length_of_mem hv
        refine List.mem_iff_getElem.mpr ⟨bank.idxOf v - (bank.idxOf q + 1), by simp; wr_omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop]
        refine (?_ : bank[_] = bank[bank.idxOf v]'hltv).trans (List.getElem_idxOf hltv)
        congr 1; wr_omega

/-- Reversing `letterSeg bank1 a ch.endLab ++ ch.nds.reverse.dropLast ++ letterSeg bank2 ch.startLab b ++ [b]`. -/
theorem chord_seg_reverse {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)
    {bank1 bank2 : List ℕ} (hnd1 : bank1.Nodup) (hnd2 : bank2.Nodup)
    {a b : ℕ} (ha : a ∈ bank1) (hb : b ∈ bank2)
    (h1 : ch.endLab ∈ bank1) (h2 : ch.startLab ∈ bank2) :
    (letterSeg bank1 a ch.endLab ++ ch.nds.reverse.dropLast ++ letterSeg bank2 ch.startLab b ++
        [b]).reverse =
      letterSeg bank2 b ch.startLab ++ ch.nds.dropLast ++ letterSeg bank1 ch.endLab a ++ [a] := by
  have hnds_rev : ch.nds.reverse = ch.nds.reverse.dropLast ++ [ch.startLab] := by
    have hne : ch.nds.reverse ≠ [] := by
      intro h; have := congrArg List.length h; simp [ch.hlen] at this
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    congr 2
    rw [List.getLast_reverse, List.head_eq_getElem_zero]
    exact ch.hfirst
  have hnds_fwd : ch.nds = ch.nds.dropLast ++ [ch.endLab] := by
    have hne : ch.nds ≠ [] := by
      intro h; have := congrArg List.length h; simp [ch.hlen] at this
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    congr 2
    rw [List.getLast_eq_getElem]
    have hlen : ch.nds.length - 1 = ch.Φ.length := by have := ch.hlen; wr_omega
    refine (?_ : ch.nds[ch.nds.length - 1]'(by have := ch.hlen; wr_omega) =
      ch.nds[ch.Φ.length]'(by have := ch.hlen; wr_omega)).trans ch.hlast
    congr 1
  have hseg2 : [ch.startLab] ++ (letterSeg bank2 ch.startLab b ++ [b]).tail =
      letterSeg bank2 ch.startLab b ++ [b] := by
    by_cases h : bank2.idxOf ch.startLab = bank2.idxOf b
    · have heq : ch.startLab = b := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h2),
          ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)]; congr 1
      subst heq; simp [letterSeg_self]
    · obtain ⟨tl, htl⟩ := letterSeg_cons h2 hb h
      rw [htl]; simp
  have hseg1 : [ch.endLab] ++ (letterSeg bank1 ch.endLab a ++ [a]).tail =
      letterSeg bank1 ch.endLab a ++ [a] := by
    by_cases h : bank1.idxOf ch.endLab = bank1.idxOf a
    · have heq : ch.endLab = a := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h1),
          ← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)]; congr 1
      subst heq; simp [letterSeg_self]
    · obtain ⟨tl, htl⟩ := letterSeg_cons h1 ha h
      rw [htl]; simp
  have h1' := letterSeg_append_reverse hnd1 ha h1
  have h2' := letterSeg_append_reverse hnd2 h2 hb
  have hLHS : letterSeg bank1 a ch.endLab ++ ch.nds.reverse.dropLast ++
      letterSeg bank2 ch.startLab b ++ [b] =
      letterSeg bank1 a ch.endLab ++ ch.nds.reverse ++
        (letterSeg bank2 ch.startLab b ++ [b]).tail := by
    conv_rhs => rw [hnds_rev]
    simp only [List.append_assoc]
    congr 2
    exact hseg2.symm
  have hRHS : letterSeg bank2 b ch.startLab ++ ch.nds.dropLast ++
      letterSeg bank1 ch.endLab a ++ [a] =
      letterSeg bank2 b ch.startLab ++ ch.nds ++
        (letterSeg bank1 ch.endLab a ++ [a]).tail := by
    conv_rhs => rw [hnds_fwd]
    simp only [List.append_assoc]
    congr 2
    exact hseg1.symm
  rw [hLHS, hRHS, List.reverse_append, List.reverse_append, List.reverse_reverse]
  have ht2 : (letterSeg bank2 ch.startLab b ++ [b]).tail.reverse = letterSeg bank2 b ch.startLab := by
    have hrev := congrArg List.reverse hseg2
    rw [List.reverse_append, List.reverse_singleton, h2'] at hrev
    exact List.append_cancel_right hrev
  have ht1 : (letterSeg bank1 a ch.endLab).reverse = (letterSeg bank1 ch.endLab a ++ [a]).tail := by
    have hrev := h1'
    rw [List.reverse_append, List.reverse_singleton] at hrev
    have hrev2 : [ch.endLab] ++ (letterSeg bank1 a ch.endLab).reverse =
        [ch.endLab] ++ (letterSeg bank1 ch.endLab a ++ [a]).tail := by
      rw [hseg1]; exact hrev
    exact List.append_cancel_left hrev2
  rw [ht2, ht1, List.append_assoc]

/-- Symmetric form for a forward chord `ch.nds.dropLast`. -/
theorem chord_fwd_seg_reverse {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)
    {bank1 bank2 : List ℕ} (hnd1 : bank1.Nodup) (hnd2 : bank2.Nodup)
    {a b : ℕ} (ha : a ∈ bank1) (hb : b ∈ bank2)
    (h1 : ch.startLab ∈ bank1) (h2 : ch.endLab ∈ bank2) :
    (letterSeg bank1 a ch.startLab ++ ch.nds.dropLast ++ letterSeg bank2 ch.endLab b ++
        [b]).reverse =
      letterSeg bank2 b ch.endLab ++ ch.nds.reverse.dropLast ++ letterSeg bank1 ch.startLab a ++
        [a] := by
  have h := congrArg List.reverse (chord_seg_reverse ch hnd2 hnd1 hb ha h2 h1)
  rw [List.reverse_reverse] at h
  exact h.symm

/-- Index of an element in a rotated list vs the original list. -/
theorem idxOf_rotate_eq {L : List ℕ} (hnd : L.Nodup) (r : ℕ) {v : ℕ} (hv : v ∈ L) :
    (L.rotate r).idxOf v = (L.idxOf v + L.length - r % L.length) % L.length := by
  have hlt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hv
  have hpos : 0 < L.length := by wr_omega
  have hnd' : (L.rotate r).Nodup := List.nodup_rotate.mpr hnd
  have hget : (L.rotate r)[(L.idxOf v + L.length - r % L.length) % L.length]'(by
      rw [List.length_rotate]; exact Nat.mod_lt _ hpos) = v := by
    rw [List.getElem_rotate]
    have hrm := Nat.mod_lt r hpos
    have hmod : ((L.idxOf v + L.length - r % L.length) % L.length + r) % L.length = L.idxOf v := by
      have hdiv := Nat.mod_add_div r L.length
      rw [Nat.mod_add_mod,
        show (L.idxOf v + L.length - r % L.length) + r =
          (L.idxOf v + L.length - r % L.length) + (r % L.length + L.length * (r / L.length)) by wr_omega,
        show (L.idxOf v + L.length - r % L.length) + (r % L.length + L.length * (r / L.length)) =
          (L.idxOf v + L.length) + L.length * (r / L.length) by wr_omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    simp only [hmod]
    exact List.getElem_idxOf hlt
  have hi := hnd'.idxOf_getElem ((L.idxOf v + L.length - r % L.length) % L.length)
    (by rw [List.length_rotate]; exact Nat.mod_lt _ hpos)
  rw [hget] at hi; exact hi

/-- `letterSteps` is invariant under cyclic rotation of indices. -/
theorem letterSteps_of_rotate {L : List ℕ} (hnd : L.Nodup) (r : ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) :
    letterSteps L.length i j =
      letterSteps (L.rotate r).length ((L.rotate r).idxOf L[i]) ((L.rotate r).idxOf L[j]) := by
  rw [List.length_rotate, idxOf_rotate_eq hnd r (List.getElem_mem hi),
    idxOf_rotate_eq hnd r (List.getElem_mem hj), hnd.idxOf_getElem, hnd.idxOf_getElem]
  unfold letterSteps
  have hpos : 0 < L.length := by wr_omega
  have hrm := Nat.mod_lt r hpos
  rcases letter_mod_lt_two (x := i + L.length - r % L.length) (L := L.length) (by wr_omega) with
    ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
  rcases letter_mod_lt_two (x := j + L.length - r % L.length) (L := L.length) (by wr_omega) with
    ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
  · rw [hi2, hj2]; congr 1; wr_omega
  · rw [hi2, hj2]
    rw [show (i + L.length - r % L.length) + L.length - (j + L.length - r % L.length - L.length) =
      (i + L.length - j) + L.length by wr_omega, Nat.add_mod_right]
  · rw [hi2, hj2]
    rw [show (i + L.length - r % L.length - L.length) + L.length - (j + L.length - r % L.length) =
      i - j by wr_omega]
    have hge : j ≤ i := by wr_omega
    rw [show i + L.length - j = (i - j) + L.length by wr_omega, Nat.add_mod_right]
  · rw [hi2, hj2]; congr 1; wr_omega

theorem crossHostSteps_of_lt {L a b : ℕ} (hab : a < b) (hb : b < L) :
    letterSteps L b a = b - a := by
  unfold letterSteps
  rw [show b + L - a = (b - a) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]

theorem crossHostSteps_of_gt {L a b : ℕ} (hab : a < b) (hb : b < L) :
    letterSteps L a b = a + L - b := by
  unfold letterSteps
  exact Nat.mod_eq_of_lt (by wr_omega)

/-- `letterArcLabs` on `L` equals `letterArcLabs` on `L.rotate r` from the rotated index. -/
theorem arcLabs_rotate {L : List ℕ} (hnd : L.Nodup) (r i₀ steps : ℕ) (hi₀ : i₀ < L.length) :
    letterArcLabs L i₀ steps =
      letterArcLabs (L.rotate r) ((L.rotate r).idxOf L[i₀]) steps := by
  have hpos : 0 < L.length := by wr_omega
  have hrm := Nat.mod_lt r hpos
  apply List.ext_getElem (by simp [letterArcLabs])
  intro d hd1 hd2
  have hd : d < steps := by simpa [letterArcLabs] using hd1
  simp only [letterArcLabs, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
    List.getD_eq_getElem _ _ (by rw [List.length_rotate]; exact Nat.mod_lt _ hpos),
    List.getElem_rotate]
  congr 1
  rw [List.length_rotate, idxOf_rotate_eq hnd r (List.getElem_mem hi₀), hnd.idxOf_getElem]
  have hdiv := Nat.mod_add_div r L.length
  have h2 : ((i₀ + L.length - r % L.length) % L.length + r) % L.length = i₀ := by
    rw [Nat.mod_add_mod,
      show (i₀ + L.length - r % L.length) + r =
        (i₀ + L.length - r % L.length) + (r % L.length + L.length * (r / L.length)) by wr_omega,
      show (i₀ + L.length - r % L.length) + (r % L.length + L.length * (r / L.length)) =
        (i₀ + L.length) + L.length * (r / L.length) by wr_omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  rw [Nat.mod_add_mod]
  have h3 : ((i₀ + L.length - r % L.length) % L.length + d + r) % L.length =
      (((i₀ + L.length - r % L.length) % L.length + r) + d) % L.length := by congr 1; wr_omega
  rw [h3]
  conv_rhs => rw [← Nat.mod_add_mod, h2]

theorem letterSeg_via_endpoint {bank : List ℕ} {p m q : ℕ}
    (hm : m = p ∨ m = q) :
    letterSeg bank p m ++ letterSeg bank m q = letterSeg bank p q := by
  rcases hm with rfl | rfl
  · rw [letterSeg_self, List.nil_append]
  · rw [letterSeg_self, List.append_nil]

end

end MinorDecomp
