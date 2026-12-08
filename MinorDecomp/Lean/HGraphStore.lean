module

public import MinorDecomp.Lean.SBDMath
public import WordRAM.Std.Array
public import WordRAM.Sep.CostSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Dynamic Word-RAM hypergraph store (Korhonen, Section 3.6, Lemma 3.9 parts 1–2)

This file defines the arena-backed dynamic hypergraph data structure `HGStore` in `WordRAM.Sep`
for Korhonen, *Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree
Decompositions, and More*, arXiv:2411.02658v1, Section 3.6:

* `ValidSLL` / `ValidDLL`: algebraic invariants for singly-linked (per-hyperedge) and
  doubly-linked (per-vertex) incidence lists over `1`-based incidence slots (`0` = nil).
* `HGLayout`, `HGState`, `HGState.Valid`, `HGState.toHGraph : HGraph ℕ ℕ`, and `hgAssn`.
* `hgInit`: allocate and initialize an empty hypergraph store from `Assn.tank` in `O(1)` Word-RAM
  steps (given zeroed tank of `hgSpace capV capE capI` words).
* **Korhonen, Lemma 3.9 (`lem:hypergraph_impl1`), parts 1–2**:
  - `hgAddEdge`: add an empty hyperedge in `O(1)` time;
  - `hgAddInc`: add a vertex `v ∉ V(e)` to an active hyperedge `e` in `O(1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Small `List` and `Assn.list` helpers -/

lemma hg_getD_set_self {l : List ℕ} {i x : ℕ} (hi : i < l.length) :
    (l.set i x).getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

lemma hg_getD_set_ne {l : List ℕ} {i j x : ℕ} (hne : i ≠ j) :
    (l.set i x).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]

lemma hg_headD_of_ne_nil {l : List ℕ} (hne : l ≠ []) : l.headD 0 = l.head hne := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

lemma hg_list_replicate_split (h m n : ℕ) :
    Assn.list h (List.replicate (m + n) 0) =
      Assn.list h (List.replicate m 0) * Assn.list (h + m) (List.replicate n 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

lemma hg_list_four (h a b c d : ℕ) :
    Assn.list h [a, b, c, d] =
      (h ↦ a) * (h + 1 ↦ b) * (h + 2 ↦ c) * (h + 3 ↦ d) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

lemma hg_list_thirteen (h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) *
      (h + 4 ↦ a4) * (h + 5 ↦ a5) * (h + 6 ↦ a6) * (h + 7 ↦ a7) *
      (h + 8 ↦ a8) * (h + 9 ↦ a9) * (h + 10 ↦ a10) * (h + 11 ↦ a11) *
      (h + 12 ↦ a12) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

/-! ## Generic `1`-based linked-list invariants (`ValidSLL`, `ValidDLL`) -/

/-- Walk a linked list through `nxt` starting at `cur` for at most `fuel` steps, stopping at `0`. -/
def slotWalk (nxt : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k + 1, cur => cur :: slotWalk nxt k (nxt.getD cur 0)

/-- Singly-linked list invariant for `slots` stored in `nxt` with head `head` and bound `cap`
(`0` is the nil sentinel; all slots satisfy `1 ≤ s < cap`). -/
structure ValidSLL (head : ℕ) (nxt : List ℕ) (cap : ℕ) (slots : List ℕ) : Prop where
  nodup : slots.Nodup
  bounds : ∀ s ∈ slots, 1 ≤ s ∧ s < cap
  head_eq : head = slots.headD 0
  step : ∀ (i : ℕ) (hi : i + 1 < slots.length),
    nxt.getD slots[i] 0 = slots[i + 1]
  last_zero : ∀ hne : slots ≠ [], nxt.getD (slots.getLast hne) 0 = 0

/-- Doubly-linked list invariant extending `ValidSLL` with backward links `prv`. -/
structure ValidDLL (head : ℕ) (prv nxt : List ℕ) (cap : ℕ) (slots : List ℕ) : Prop
    extends ValidSLL head nxt cap slots where
  first_prv : ∀ hne : slots ≠ [], prv.getD (slots.head hne) 0 = 0
  step_prv : ∀ (i : ℕ) (hi : i + 1 < slots.length),
    prv.getD slots[i + 1] 0 = slots[i]

lemma ValidSLL.nil (nxt : List ℕ) (cap : ℕ) : ValidSLL 0 nxt cap [] where
  nodup := List.nodup_nil
  bounds _ h := (List.not_mem_nil h).elim
  head_eq := rfl
  step _ hi := by simp at hi
  last_zero hne := (hne rfl).elim

lemma ValidDLL.nil (prv nxt : List ℕ) (cap : ℕ) : ValidDLL 0 prv nxt cap [] where
  toValidSLL := ValidSLL.nil nxt cap
  first_prv hne := (hne rfl).elim
  step_prv _ hi := by simp at hi

lemma ValidSLL.mono_cap {head : ℕ} {nxt : List ℕ} {cap cap' : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt cap slots) (hle : cap ≤ cap') : ValidSLL head nxt cap' slots where
  nodup := h.nodup
  bounds s hs := ⟨(h.bounds s hs).1, lt_of_lt_of_le (h.bounds s hs).2 hle⟩
  head_eq := h.head_eq
  step := h.step
  last_zero := h.last_zero

lemma ValidDLL.mono_cap {head : ℕ} {prv nxt : List ℕ} {cap cap' : ℕ} {slots : List ℕ}
    (h : ValidDLL head prv nxt cap slots) (hle : cap ≤ cap') :
    ValidDLL head prv nxt cap' slots where
  toValidSLL := h.toValidSLL.mono_cap hle
  first_prv := h.first_prv
  step_prv := h.step_prv

lemma ValidSLL.congr_nxt {head : ℕ} {nxt₁ nxt₂ : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt₁ cap slots)
    (heq : ∀ s ∈ slots, nxt₂.getD s 0 = nxt₁.getD s 0) :
    ValidSLL head nxt₂ cap slots where
  nodup := h.nodup
  bounds := h.bounds
  head_eq := h.head_eq
  step i hi := by rw [heq _ (List.getElem_mem (by wr_omega))]; exact h.step i hi
  last_zero hne := by rw [heq _ (List.getLast_mem hne)]; exact h.last_zero hne

lemma ValidDLL.congr {head : ℕ} {prv₁ prv₂ nxt₁ nxt₂ : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidDLL head prv₁ nxt₁ cap slots)
    (hp : ∀ s ∈ slots, prv₂.getD s 0 = prv₁.getD s 0)
    (hn : ∀ s ∈ slots, nxt₂.getD s 0 = nxt₁.getD s 0) :
    ValidDLL head prv₂ nxt₂ cap slots where
  toValidSLL := h.toValidSLL.congr_nxt hn
  first_prv hne := by rw [hp _ (List.head_mem hne)]; exact h.first_prv hne
  step_prv i hi := by rw [hp _ (List.getElem_mem hi)]; exact h.step_prv i hi

lemma ValidSLL.tail {head s : ℕ} {nxt : List ℕ} {cap : ℕ} {rest : List ℕ}
    (h : ValidSLL head nxt cap (s :: rest)) :
    ValidSLL (nxt.getD s 0) nxt cap rest where
  nodup := (List.nodup_cons.mp h.nodup).2
  bounds x hx := h.bounds x (List.mem_cons_of_mem s hx)
  head_eq := by
    cases rest with
    | nil => exact h.last_zero (List.cons_ne_nil s [])
    | cons b bs => exact h.step 0 (by simp)
  step i hi := h.step (i + 1) (by simpa using hi)
  last_zero hne := by
    have hlast : (s :: rest).getLast (List.cons_ne_nil s rest) = rest.getLast hne :=
      List.getLast_cons hne
    rw [← hlast]; exact h.last_zero (List.cons_ne_nil s rest)

lemma ValidSLL.slotWalk_eq {head : ℕ} {nxt : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt cap slots) :
    slotWalk nxt slots.length head = slots := by
  induction slots generalizing head with
  | nil => rfl
  | cons s rest ih =>
    have hs1 : 1 ≤ s := (h.bounds s (List.mem_cons_self ..)).1
    have hhd : head = s := h.head_eq
    subst head
    have hne : s ≠ 0 := by wr_omega
    simp only [List.length_cons]
    cases hs : s with
    | zero => exact (hne hs).elim
    | succ s' =>
      change (s' + 1) :: slotWalk nxt rest.length (nxt.getD (s' + 1) 0) = (s' + 1) :: rest
      rw [← hs, ih h.tail]

/-- Prepend a fresh slot `s` (`1 ≤ s < cap`, `s ∉ slots`, `s < nxt.length`) to a `ValidSLL`. -/
lemma ValidSLL.cons {head s : ℕ} {nxt : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidSLL head nxt cap slots) (hs1 : 1 ≤ s) (hscap : s < cap) (hs_lt : s < nxt.length)
    (hs_not : s ∉ slots) :
    ValidSLL s (nxt.set s head) cap (s :: slots) where
  nodup := List.nodup_cons.mpr ⟨hs_not, h.nodup⟩
  bounds x hx := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hs1, hscap⟩
    · exact h.bounds x hx
  head_eq := rfl
  step i hi := by
    cases i with
    | zero =>
      cases slots with
      | nil => simp at hi
      | cons b bs =>
        have hhd : head = b := h.head_eq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hg_getD_set_self hs_lt, hhd]
    | succ i' =>
      have hi' : i' + 1 < slots.length := by simpa using hi
      have hne : slots[i'] ≠ s := fun heq => hs_not (heq ▸ List.getElem_mem (by wr_omega))
      simp only [List.getElem_cons_succ]
      rw [hg_getD_set_ne (Ne.symm hne)]
      exact h.step i' hi'
  last_zero hne := by
    cases slots with
    | nil =>
      have hhd : head = 0 := h.head_eq
      change (nxt.set s head).getD s 0 = 0
      rw [hg_getD_set_self hs_lt, hhd]
    | cons b bs =>
      have hlast : (s :: b :: bs).getLast hne = (b :: bs).getLast (List.cons_ne_nil b bs) :=
        List.getLast_cons (List.cons_ne_nil b bs)
      rw [hlast]
      have hne' : (b :: bs).getLast (List.cons_ne_nil b bs) ≠ s := fun heq =>
        hs_not (heq ▸ List.getLast_mem (List.cons_ne_nil b bs))
      rw [hg_getD_set_ne (Ne.symm hne')]
      exact h.last_zero (List.cons_ne_nil b bs)

/-- Prepend a fresh slot `s` to a `ValidDLL`. -/
lemma ValidDLL.cons {head s : ℕ} {prv nxt : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidDLL head prv nxt cap slots) (hs1 : 1 ≤ s) (hscap : s < cap)
    (hs_p : s < prv.length) (hs_n : s < nxt.length) (hcap_p : cap ≤ prv.length)
    (hs_not : s ∉ slots) :
    let prv1 := prv.set s 0
    let prv2 := if head ≠ 0 then prv1.set head s else prv1
    ValidDLL s prv2 (nxt.set s head) cap (s :: slots) := by
  intro prv1 prv2
  refine ⟨h.toValidSLL.cons hs1 hscap hs_n hs_not, ?_, ?_⟩
  · intro _
    change prv2.getD s 0 = 0
    by_cases hh0 : head = 0
    · dsimp only [prv2, prv1]; rw [ite_eq_right (by wr_omega), hg_getD_set_self hs_p]
    · have hne : head ≠ s := by
        cases slots with
        | nil => exact (hh0 h.head_eq).elim
        | cons b bs =>
          rw [h.head_eq]; exact fun heq => hs_not (heq ▸ List.mem_cons_self ..)
      dsimp only [prv2, prv1]
      rw [ite_eq_left hh0, hg_getD_set_ne hne, hg_getD_set_self hs_p]
  · intro i hi
    cases i with
    | zero =>
      cases slots with
      | nil => simp at hi
      | cons b bs =>
        have hhb : head = b := h.head_eq
        have hb1 : 1 ≤ b := (h.bounds b (List.mem_cons_self ..)).1
        have hbcap : b < cap := (h.bounds b (List.mem_cons_self ..)).2
        have hhb0 : head ≠ 0 := by wr_omega
        have hb_lt : b < prv1.length := by simp [prv1]; wr_omega
        change prv2.getD b 0 = s
        dsimp only [prv2]
        rw [ite_eq_left hhb0, hhb, hg_getD_set_self hb_lt]
    | succ i' =>
      have hi' : i' + 1 < slots.length := by simpa using hi
      have hne_s : slots[i' + 1] ≠ s := fun heq => hs_not (heq ▸ List.getElem_mem hi')
      have hne_h : slots[i' + 1] ≠ head := by
        cases slots with
        | nil => simp at hi'
        | cons b bs =>
          have hhb : head = b := h.head_eq
          rw [hhb]
          have hnd := (List.nodup_cons.mp h.nodup).1
          exact fun heq => hnd (heq ▸ List.getElem_mem (by simpa using hi'))
      simp only [List.getElem_cons_succ]
      have hget : prv2.getD slots[i' + 1] 0 = prv.getD slots[i' + 1] 0 := by
        dsimp only [prv2, prv1]
        split_ifs with hh0
        · rw [hg_getD_set_ne (Ne.symm hne_h), hg_getD_set_ne (Ne.symm hne_s)]
        · rw [hg_getD_set_ne (Ne.symm hne_s)]
      rw [hget]
      exact h.step_prv i' hi'

/-- Unlink an existing slot `s ∈ slots` from a `ValidDLL` in `O(1)`. -/
lemma ValidDLL.erase {head s : ℕ} {prv nxt : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidDLL head prv nxt cap slots) (hs : s ∈ slots)
    (hcap_p : cap ≤ prv.length) (hcap_n : cap ≤ nxt.length) :
    let p := prv.getD s 0
    let q := nxt.getD s 0
    let head' := if p = 0 then q else head
    let nxt' := if p = 0 then nxt else nxt.set p q
    let prv' := if q = 0 then prv else prv.set q p
    ValidDLL head' prv' nxt' cap (slots.erase s) := by
  intro p q head' nxt' prv'
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  have hnd := h.nodup
  have hidx_inj : ∀ a (ha : a < slots.length) b (hb : b < slots.length),
      slots[a] = slots[b] → a = b := fun a ha b hb heq => by
    have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
    exact congrArg Fin.val this
  have hp_eq : p = if hk0 : k = 0 then 0 else slots[k - 1]'(by wr_omega) := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [dite_eq_left rfl]
      have hne : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hhd : slots.head hne = slots[0] := List.head_eq_getElem_zero hne
      dsimp only [p]; rw [← hhd]; exact h.first_prv hne
    · rw [dite_eq_right hk0]
      have hstep := h.step_prv (k - 1) (by wr_omega)
      have heq : k - 1 + 1 = k := by wr_omega
      have hget : slots[k - 1 + 1]'(by wr_omega) = slots[k]'hk := by congr 1
      dsimp only [p]; rw [← hget]; exact hstep
  have hq_eq : q = if hkl : k + 1 < slots.length then slots[k + 1]'hkl else 0 := by
    by_cases hkl : k + 1 < slots.length
    · rw [dite_eq_left hkl]; exact h.step k hkl
    · rw [dite_eq_right hkl]
      have hne : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hlast : slots.getLast hne = slots[k] := by
        rw [List.getLast_eq_getElem]; congr 1; wr_omega
      dsimp only [q]; rw [← hlast]; exact h.last_zero hne
  have herase_eq : slots.erase slots[k] = slots.take k ++ slots.drop (k + 1) := by
    have hsplit : slots = slots.take k ++ slots[k] :: slots.drop (k + 1) := by
      have := List.take_append_drop k slots
      rw [List.drop_eq_getElem_cons hk] at this
      exact this.symm
    have hnot : slots[k] ∉ slots.take k := by
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hj_lt : j < k := by rw [List.length_take] at hj; wr_omega
      rw [List.getElem_take] at hjeq
      have := hidx_inj j (by wr_omega) k hk hjeq; wr_omega
    have her : (slots.take k ++ slots[k] :: slots.drop (k + 1)).erase slots[k] =
        slots.take k ++ slots.drop (k + 1) := by
      rw [List.erase_append_right _ hnot, List.erase_cons_head]
    exact (congrArg (fun l => l.erase slots[k]) hsplit).trans her
  wr_set slots' := slots.erase slots[k]
  have hlen' : slots'.length = slots.length - 1 := by
    rw [herase_eq, List.length_append, List.length_take, List.length_drop]; wr_omega
  have hget' : ∀ (i : ℕ) (hi : i < slots'.length),
      slots'[i] = if hlt : i < k then slots[i]'(by wr_omega) else slots[i + 1]'(by wr_omega) := by
    intro i hi
    have htake_len : (slots.take k).length = k := by rw [List.length_take]; wr_omega
    by_cases hlt : i < k
    · rw [dite_eq_left hlt]
      simp only [slots', herase_eq]
      rw [List.getElem_append_left (by wr_omega), List.getElem_take]
    · rw [dite_eq_right hlt]
      simp only [slots', herase_eq]
      rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
      congr 1; wr_omega
  have hp0_iff : p = 0 ↔ k = 0 := by
    rw [hp_eq]
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [dite_eq_right hk0]
      have h1 := (h.bounds slots[k - 1] (List.getElem_mem (by wr_omega))).1
      wr_omega
  have hq0_iff : q = 0 ↔ ¬ k + 1 < slots.length := by
    rw [hq_eq]
    by_cases hkl : k + 1 < slots.length
    · rw [dite_eq_left hkl]
      have h1 := (h.bounds slots[k + 1] (List.getElem_mem hkl)).1
      wr_omega
    · simp [hkl]
  have hp_lt : p ≠ 0 → p < nxt.length := fun hp => by
    have hk0 : k ≠ 0 := fun h0 => hp (hp0_iff.mpr h0)
    rw [hp_eq, dite_eq_right hk0]
    exact lt_of_lt_of_le (h.bounds _ (List.getElem_mem (by wr_omega))).2 hcap_n
  have hq_lt : q ≠ 0 → q < prv.length := fun hq => by
    have hkl : k + 1 < slots.length := by
      by_contra hnot; exact hq (hq0_iff.mpr hnot)
    rw [hq_eq, dite_eq_left hkl]
    exact lt_of_lt_of_le (h.bounds _ (List.getElem_mem hkl)).2 hcap_p
  refine ⟨⟨hnd.erase _, fun x hx => h.bounds x (List.mem_of_mem_erase hx), ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `head_eq`
    by_cases hk0 : k = 0
    · have hp0 : p = 0 := hp0_iff.mpr hk0
      simp only [head', hp0, ↓reduceIte]
      by_cases hkl : k + 1 < slots.length
      · rw [hq_eq, dite_eq_left hkl]
        have hpos : 0 < slots'.length := by wr_omega
        have hne : slots' ≠ [] := List.ne_nil_of_length_pos hpos
        rw [hg_headD_of_ne_nil hne, List.head_eq_getElem_zero hne, hget' 0 hpos,
          dite_eq_right (by wr_omega)]
        congr 1; wr_omega
      · rw [hq_eq, dite_eq_right hkl]
        have hemp : slots' = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
        simp [hemp]
    · have hpne : p ≠ 0 := fun h0 => hk0 (hp0_iff.mp h0)
      simp only [head', hpne, ↓reduceIte]
      have hpos : 0 < slots'.length := by wr_omega
      have hne : slots' ≠ [] := List.ne_nil_of_length_pos hpos
      have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      rw [h.head_eq, hg_headD_of_ne_nil hne_s, List.head_eq_getElem_zero hne_s,
        hg_headD_of_ne_nil hne, List.head_eq_getElem_zero hne, hget' 0 hpos,
        dite_eq_left (by wr_omega)]
  · -- `step`
    intro i hi
    have hi0 : i < slots'.length := by wr_omega
    rw [hget' i hi0, hget' (i + 1) hi]
    by_cases hlt1 : i + 1 < k
    · have hlt0 : i < k := by wr_omega
      rw [dite_eq_left hlt0, dite_eq_left hlt1]
      have hne_p : slots[i] ≠ p := by
        intro heq
        by_cases hk0 : k = 0
        · wr_omega
        · rw [hp_eq, dite_eq_right hk0] at heq
          have := hidx_inj i (by wr_omega) (k - 1) (by wr_omega) heq; wr_omega
      dsimp only [nxt']
      split_ifs with hp0
      · exact h.step i (by wr_omega)
      · rw [hg_getD_set_ne (Ne.symm hne_p)]; exact h.step i (by wr_omega)
    · by_cases heq_k : i + 1 = k
      · have hlt0 : i < k := by wr_omega
        have hnot1 : ¬ i + 1 < k := by wr_omega
        rw [dite_eq_left hlt0, dite_eq_right hnot1]
        have hk0 : k ≠ 0 := by wr_omega
        have hpne : p ≠ 0 := fun h0 => hk0 (hp0_iff.mp h0)
        have hpi : slots[i] = p := by rw [hp_eq, dite_eq_right hk0]; congr 1; wr_omega
        have hkl : k + 1 < slots.length := by wr_omega
        have hqi : q = slots[i + 1 + 1] := by rw [hq_eq, dite_eq_left hkl]; congr 1; wr_omega
        dsimp only [nxt']
        rw [ite_eq_right hpne, hpi, hg_getD_set_self (hp_lt hpne), hqi]
      · have hnot0 : ¬ i < k := by wr_omega
        have hnot1 : ¬ i + 1 < k := by wr_omega
        rw [dite_eq_right hnot0, dite_eq_right hnot1]
        have hne_p : slots[i + 1] ≠ p := by
          intro heq
          by_cases hk0 : k = 0
          · rw [hp_eq, dite_eq_left hk0] at heq
            have := (h.bounds slots[i + 1] (List.getElem_mem (by wr_omega))).1; wr_omega
          · rw [hp_eq, dite_eq_right hk0] at heq
            have := hidx_inj (i + 1) (by wr_omega) (k - 1) (by wr_omega) heq; wr_omega
        dsimp only [nxt']
        split_ifs with hp0
        · exact h.step (i + 1) (by wr_omega)
        · rw [hg_getD_set_ne (Ne.symm hne_p)]; exact h.step (i + 1) (by wr_omega)
  · -- `last_zero`
    intro hne
    have hpos : 0 < slots'.length := List.length_pos_of_ne_nil hne
    rw [List.getLast_eq_getElem, hget' (slots'.length - 1) (by wr_omega)]
    by_cases hlt : slots'.length - 1 < k
    · rw [dite_eq_left hlt]
      have hk_last : k = slots.length - 1 := by wr_omega
      have hk0 : k ≠ 0 := by wr_omega
      have hpne : p ≠ 0 := fun h0 => hk0 (hp0_iff.mp h0)
      have hq0 : q = 0 := hq0_iff.mpr (by wr_omega)
      have hpeq : slots[slots'.length - 1] = p := by rw [hp_eq, dite_eq_right hk0]; congr 1; wr_omega
      dsimp only [nxt']
      rw [ite_eq_right hpne, hpeq, hg_getD_set_self (hp_lt hpne), hq0]
    · rw [dite_eq_right hlt]
      have hlast_idx : slots'.length - 1 + 1 = slots.length - 1 := by wr_omega
      have hne_p : slots[slots'.length - 1 + 1] ≠ p := by
        intro heq
        by_cases hk0 : k = 0
        · rw [hp_eq, dite_eq_left hk0] at heq
          have := (h.bounds slots[slots'.length - 1 + 1] (List.getElem_mem (by wr_omega))).1; wr_omega
        · rw [hp_eq, dite_eq_right hk0] at heq
          have := hidx_inj (slots'.length - 1 + 1) (by wr_omega) (k - 1) (by wr_omega) heq; wr_omega
      have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hlast_s : slots[slots'.length - 1 + 1]'(by wr_omega) = slots.getLast hne_s := by
        rw [List.getLast_eq_getElem]; congr 1
      dsimp only [nxt']
      split_ifs with hp0
      · rw [hlast_s]; exact h.last_zero hne_s
      · rw [hg_getD_set_ne (Ne.symm hne_p), hlast_s]; exact h.last_zero hne_s
  · -- `first_prv`
    intro hne
    have hpos : 0 < slots'.length := List.length_pos_of_ne_nil hne
    rw [List.head_eq_getElem_zero hne, hget' 0 hpos]
    by_cases hk0 : k = 0
    · rw [dite_eq_right (by wr_omega)]
      have hkl : k + 1 < slots.length := by wr_omega
      have hqne : q ≠ 0 := fun h0 => hq0_iff.mp h0 hkl
      have hp0 : p = 0 := hp0_iff.mpr hk0
      have hqeq : slots[0 + 1] = q := by rw [hq_eq, dite_eq_left hkl]; congr 1; wr_omega
      dsimp only [prv']
      rw [ite_eq_right hqne, hqeq, hg_getD_set_self (hq_lt hqne), hp0]
    · rw [dite_eq_left (by wr_omega)]
      have hne_q : slots[0] ≠ q := by
        intro heq
        by_cases hkl : k + 1 < slots.length
        · rw [hq_eq, dite_eq_left hkl] at heq
          have := hidx_inj 0 (by wr_omega) (k + 1) hkl heq; wr_omega
        · rw [hq_eq, dite_eq_right hkl] at heq
          have := (h.bounds slots[0] (List.getElem_mem (by wr_omega))).1; wr_omega
      have hne_s : slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hhd_s : slots[0]'(by wr_omega) = slots.head hne_s := (List.head_eq_getElem_zero hne_s).symm
      dsimp only [prv']
      split_ifs with hq0
      · rw [hhd_s]; exact h.first_prv hne_s
      · rw [hg_getD_set_ne (Ne.symm hne_q), hhd_s]; exact h.first_prv hne_s
  · -- `step_prv`
    intro i hi
    have hi0 : i < slots'.length := by wr_omega
    rw [hget' i hi0, hget' (i + 1) hi]
    by_cases hlt1 : i + 1 < k
    · have hlt0 : i < k := by wr_omega
      rw [dite_eq_left hlt0, dite_eq_left hlt1]
      have hne_q : slots[i + 1] ≠ q := by
        intro heq
        by_cases hkl : k + 1 < slots.length
        · rw [hq_eq, dite_eq_left hkl] at heq
          have := hidx_inj (i + 1) (by wr_omega) (k + 1) hkl heq; wr_omega
        · rw [hq_eq, dite_eq_right hkl] at heq
          have := (h.bounds slots[i + 1] (List.getElem_mem (by wr_omega))).1; wr_omega
      dsimp only [prv']
      split_ifs with hq0
      · exact h.step_prv i (by wr_omega)
      · rw [hg_getD_set_ne (Ne.symm hne_q)]; exact h.step_prv i (by wr_omega)
    · by_cases heq_k : i + 1 = k
      · have hlt0 : i < k := by wr_omega
        have hnot1 : ¬ i + 1 < k := by wr_omega
        rw [dite_eq_left hlt0, dite_eq_right hnot1]
        have hkl : k + 1 < slots.length := by wr_omega
        have hqne : q ≠ 0 := fun h0 => hq0_iff.mp h0 hkl
        have hqi : slots[i + 1 + 1] = q := by rw [hq_eq, dite_eq_left hkl]; congr 1; wr_omega
        have hpi : p = slots[i] := by rw [hp_eq, dite_eq_right (by wr_omega)]; congr 1; wr_omega
        dsimp only [prv']
        rw [ite_eq_right hqne, hqi, hg_getD_set_self (hq_lt hqne), hpi]
      · have hnot0 : ¬ i < k := by wr_omega
        have hnot1 : ¬ i + 1 < k := by wr_omega
        rw [dite_eq_right hnot0, dite_eq_right hnot1]
        have hne_q : slots[i + 1 + 1] ≠ q := by
          intro heq
          by_cases hkl : k + 1 < slots.length
          · rw [hq_eq, dite_eq_left hkl] at heq
            have := hidx_inj (i + 1 + 1) (by wr_omega) (k + 1) hkl heq; wr_omega
          · rw [hq_eq, dite_eq_right hkl] at heq
            have := (h.bounds slots[i + 1 + 1] (List.getElem_mem (by wr_omega))).1; wr_omega
        dsimp only [prv']
        split_ifs with hq0
        · exact h.step_prv (i + 1) (by wr_omega)
        · rw [hg_getD_set_ne (Ne.symm hne_q)]; exact h.step_prv (i + 1) (by wr_omega)

/-! ## Hypergraph store layout, state, invariant, and separation-logic assertion -/

/-- Base addresses of a dynamic hypergraph store in Word-RAM memory. -/
structure HGLayout where
  descP : ℕ
  hdrP : ℕ
  vDegP : ℕ
  vIncHeadP : ℕ
  vMarkP : ℕ
  eActiveP : ℕ
  eSizeP : ℕ
  eIncHeadP : ℕ
  eMarkP : ℕ
  incVP : ℕ
  incEP : ℕ
  viPrevP : ℕ
  viNextP : ℕ
  eiNextP : ℕ

/-- The 13-word descriptor table stored at `L.descP`. -/
def HGLayout.descList (L : HGLayout) : List ℕ :=
  [L.hdrP, L.vDegP, L.vIncHeadP, L.vMarkP,
   L.eActiveP, L.eSizeP, L.eIncHeadP, L.eMarkP,
   L.incVP, L.incEP, L.viPrevP, L.viNextP, L.eiNextP]

/-- Total tank words required to allocate a fresh `HGStore` of capacities `(capV, capE, capI)`. -/
def hgSpace (capV capE capI : ℕ) : ℕ :=
  13 + 4 + 3 * capV + 4 * capE + 5 * capI

/-- Canonical contiguous `HGLayout` starting at base address `h`. -/
def mkHGLayout (h capV capE capI : ℕ) : HGLayout where
  descP := h
  hdrP := h + 13
  vDegP := h + 17
  vIncHeadP := h + 17 + capV
  vMarkP := h + 17 + 2 * capV
  eActiveP := h + 17 + 3 * capV
  eSizeP := h + 17 + 3 * capV + capE
  eIncHeadP := h + 17 + 3 * capV + 2 * capE
  eMarkP := h + 17 + 3 * capV + 3 * capE
  incVP := h + 17 + 3 * capV + 4 * capE
  incEP := h + 17 + 3 * capV + 4 * capE + capI
  viPrevP := h + 17 + 3 * capV + 4 * capE + 2 * capI
  viNextP := h + 17 + 3 * capV + 4 * capE + 3 * capI
  eiNextP := h + 17 + 3 * capV + 4 * capE + 4 * capI

/-- Logical state of a dynamic hypergraph store. -/
structure HGState where
  capV : ℕ
  capE : ℕ
  capI : ℕ
  edgeNext : ℕ
  incNext : ℕ
  numEdges : ℕ
  totalInc : ℕ
  vDeg : List ℕ
  vIncHead : List ℕ
  vMark : List ℕ
  eActive : List ℕ
  eSize : List ℕ
  eIncHead : List ℕ
  eMark : List ℕ
  incV : List ℕ
  incE : List ℕ
  viPrev : List ℕ
  viNext : List ℕ
  eiNext : List ℕ

/-- Initial empty hypergraph state of capacities `(capV, capE, capI)` (requires `1 ≤ capI`). -/
def emptyHGState (capV capE capI : ℕ) : HGState where
  capV := capV
  capE := capE
  capI := capI
  edgeNext := 0
  incNext := 1
  numEdges := 0
  totalInc := 0
  vDeg := List.replicate capV 0
  vIncHead := List.replicate capV 0
  vMark := List.replicate capV 0
  eActive := List.replicate capE 0
  eSize := List.replicate capE 0
  eIncHead := List.replicate capE 0
  eMark := List.replicate capE 0
  incV := List.replicate capI 0
  incE := List.replicate capI 0
  viPrev := List.replicate capI 0
  viNext := List.replicate capI 0
  eiNext := List.replicate capI 0

/-- Incidence slots currently in vertex `v`'s doubly-linked list. -/
def HGState.vSlots (S : HGState) (v : ℕ) : List ℕ :=
  slotWalk S.viNext (S.vDeg.getD v 0) (S.vIncHead.getD v 0)

/-- Incidence slots currently in hyperedge `e`'s singly-linked list. -/
def HGState.eSlots (S : HGState) (e : ℕ) : List ℕ :=
  slotWalk S.eiNext (S.eSize.getD e 0) (S.eIncHead.getD e 0)

/-- The mathematical hypergraph `HGraph ℕ ℕ` represented by `S`. -/
def HGState.toHGraph (S : HGState) : HGraph ℕ ℕ where
  edges := (Finset.range S.edgeNext).filter fun e => S.eActive.getD e 0 = 1
  inc := fun e => ((S.eSlots e).map fun s => S.incV.getD s 0).toFinset

/-- Full structural validity invariant of `HGState`. -/
structure HGState.Valid (S : HGState) : Prop where
  len_vDeg : S.vDeg.length = S.capV
  len_vIncHead : S.vIncHead.length = S.capV
  len_vMark : S.vMark.length = S.capV
  len_eActive : S.eActive.length = S.capE
  len_eSize : S.eSize.length = S.capE
  len_eIncHead : S.eIncHead.length = S.capE
  len_eMark : S.eMark.length = S.capE
  len_incV : S.incV.length = S.capI
  len_incE : S.incE.length = S.capI
  len_viPrev : S.viPrev.length = S.capI
  len_viNext : S.viNext.length = S.capI
  len_eiNext : S.eiNext.length = S.capI
  incNext_pos : 1 ≤ S.incNext
  incNext_le : S.incNext ≤ S.capI
  edgeNext_le : S.edgeNext ≤ S.capE
  vMark_zero : S.vMark = List.replicate S.capV 0
  eMark_zero : S.eMark = List.replicate S.capE 0
  eActive_bin : ∀ e, S.eActive.getD e 0 = 0 ∨ S.eActive.getD e 0 = 1
  eActive_ge : ∀ e, S.edgeNext ≤ e → S.eActive.getD e 0 = 0
  numEdges_eq : S.numEdges = S.toHGraph.edges.card
  totalInc_eq : S.totalInc = S.toHGraph.edges.sum fun e => (S.toHGraph.inc e).card
  vDLL : ∀ v < S.capV,
    ValidDLL (S.vIncHead.getD v 0) S.viPrev S.viNext S.incNext (S.vSlots v) ∧
    (S.vSlots v).length = S.vDeg.getD v 0 ∧
    ∀ s ∈ S.vSlots v, S.incV.getD s 0 = v ∧ S.eActive.getD (S.incE.getD s 0) 0 = 1
  eSLL : ∀ e < S.capE,
    (S.eActive.getD e 0 = 1 →
      ValidSLL (S.eIncHead.getD e 0) S.eiNext S.incNext (S.eSlots e) ∧
      (S.eSlots e).length = S.eSize.getD e 0 ∧
      ((S.eSlots e).map fun s => S.incV.getD s 0).Nodup ∧
      ∀ s ∈ S.eSlots e, S.incE.getD s 0 = e ∧ S.incV.getD s 0 < S.capV) ∧
    (S.eActive.getD e 0 = 0 → S.eSize.getD e 0 = 0 ∧ S.eIncHead.getD e 0 = 0)
  duality : ∀ s, 1 ≤ s → s < S.incNext →
    (s ∈ S.vSlots (S.incV.getD s 0) ↔
      s ∈ S.eSlots (S.incE.getD s 0) ∧ S.eActive.getD (S.incE.getD s 0) 0 = 1)

/-- Separation-logic heap assertion owning the descriptor and all arrays of an `HGStore`. -/
def hgAssn (L : HGLayout) (S : HGState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
  Assn.list L.vDegP S.vDeg *
  Assn.list L.vIncHeadP S.vIncHead *
  Assn.list L.vMarkP S.vMark *
  Assn.list L.eActiveP S.eActive *
  Assn.list L.eSizeP S.eSize *
  Assn.list L.eIncHeadP S.eIncHead *
  Assn.list L.eMarkP S.eMark *
  Assn.list L.incVP S.incV *
  Assn.list L.incEP S.incE *
  Assn.list L.viPrevP S.viPrev *
  Assn.list L.viNextP S.viNext *
  Assn.list L.eiNextP S.eiNext

lemma emptyHGState_valid {capV capE capI : ℕ} (hI : 1 ≤ capI) :
    (emptyHGState capV capE capI).Valid := by
  have hge : ∀ (n i : ℕ), (List.replicate n 0).getD i 0 = 0 := fun n i => by
    by_cases hi : i < n
    · simp [List.getD_eq_getElem?_getD, hi]
    · have hle : (List.replicate n 0).length ≤ i := by simp; wr_omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  have hvS : ∀ v, (emptyHGState capV capE capI).vSlots v = [] := fun v => by
    simp [HGState.vSlots, emptyHGState, slotWalk]
  have heS : ∀ e, (emptyHGState capV capE capI).eSlots e = [] := fun e => by
    simp [HGState.eSlots, emptyHGState, slotWalk]
  refine ⟨by simp [emptyHGState], by simp [emptyHGState], by simp [emptyHGState],
    by simp [emptyHGState], by simp [emptyHGState], by simp [emptyHGState],
    by simp [emptyHGState], by simp [emptyHGState], by simp [emptyHGState],
    by simp [emptyHGState], by simp [emptyHGState], by simp [emptyHGState],
    le_rfl, hI, Nat.zero_le _, rfl, rfl,
    fun e => Or.inl (hge capE e), fun e _ => hge capE e,
    by simp [HGState.toHGraph, emptyHGState], by simp [HGState.toHGraph, emptyHGState],
    fun v _ => by
      rw [hvS]
      refine ⟨?_, by simp [emptyHGState], fun _ h => (List.not_mem_nil h).elim⟩
      simp only [emptyHGState, hge]; exact ValidDLL.nil _ _ _,
    fun e _ => ⟨fun h => by simp [emptyHGState] at h, fun _ => by simp [emptyHGState]⟩,
    fun s h1 h2 => by dsimp only [emptyHGState] at h2; wr_omega⟩

/-! ### Key mathematical corollaries of `HGState.Valid` -/

lemma HGState.Valid.mem_edges_iff {S : HGState} (_hV : S.Valid) {e : ℕ} :
    e ∈ S.toHGraph.edges ↔ e < S.edgeNext ∧ S.eActive.getD e 0 = 1 := by
  simp [HGState.toHGraph]

lemma HGState.Valid.eActive_lt_edgeNext {S : HGState} (hV : S.Valid) {e : ℕ}
    (ha : S.eActive.getD e 0 = 1) : e < S.edgeNext := by
  by_contra hge
  have := hV.eActive_ge e (Nat.le_of_not_lt hge)
  wr_omega

lemma HGState.Valid.eSize_eq_card_inc {S : HGState} (hV : S.Valid) {e : ℕ}
    (he : e ∈ S.toHGraph.edges) :
    S.eSize.getD e 0 = (S.toHGraph.inc e).card := by
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have ⟨_, hlen, hnd, _⟩ := (hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha
  simp only [HGState.toHGraph]
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]

lemma HGState.Valid.vDeg_eq_card_incEdges {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    S.vDeg.getD v 0 = (S.toHGraph.incEdges v).card := by
  have ⟨hdll, hlen, hvprops⟩ := hV.vDLL v hv
  have hnd_e : ((S.vSlots v).map fun s => S.incE.getD s 0).Nodup := by
    refine hdll.nodup.map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
    have hv₁ := (hvprops s₁ hs₁).1
    have ha₁ := (hvprops s₁ hs₁).2
    have hb₁ := hdll.bounds s₁ hs₁
    have hb₂ := hdll.bounds s₂ hs₂
    wr_set e₀ := S.incE.getD s₁ 0
    have he₁ : s₁ ∈ S.eSlots e₀ :=
      ((hV.duality s₁ hb₁.1 hb₁.2).mp (hv₁.symm ▸ hs₁)).1
    have he₂ : s₂ ∈ S.eSlots e₀ := by
      have : S.incE.getD s₂ 0 = e₀ := heq.symm
      rw [← this]
      exact ((hV.duality s₂ hb₂.1 hb₂.2).mp ((hvprops s₂ hs₂).1.symm ▸ hs₂)).1
    have he_lt : e₀ < S.capE :=
      lt_of_lt_of_le (hV.eActive_lt_edgeNext ha₁) hV.edgeNext_le
    have hnd_v := ((hV.eSLL e₀ he_lt).1 ha₁).2.2.1
    obtain ⟨i₁, hi₁, h1eq⟩ := List.getElem_of_mem he₁
    obtain ⟨i₂, hi₂, h2eq⟩ := List.getElem_of_mem he₂
    have heq_v : S.incV.getD (S.eSlots e₀)[i₁] 0 = S.incV.getD (S.eSlots e₀)[i₂] 0 := by
      rw [h1eq, h2eq, hv₁, (hvprops s₂ hs₂).1]
    have hinj := List.nodup_iff_injective_getElem.mp hnd_v
    have hidx := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simp only [List.getElem_map]; exact heq_v)
    have : i₁ = i₂ := congrArg Fin.val hidx
    subst this; exact h1eq.symm.trans h2eq
  have hset : ((S.vSlots v).map fun s => S.incE.getD s 0).toFinset = S.toHGraph.incEdges v := by
    ext e
    simp only [List.mem_toFinset, List.mem_map, HGraph.incEdges, Finset.mem_filter,
      hV.mem_edges_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hv_s := (hvprops s hs).1
      have ha_s := (hvprops s hs).2
      have hb := hdll.bounds s hs
      have hse := ((hV.duality s hb.1 hb.2).mp (hv_s.symm ▸ hs)).1
      refine ⟨⟨hV.eActive_lt_edgeNext ha_s, ha_s⟩, ?_⟩
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]
      exact ⟨s, hse, hv_s⟩
    · rintro ⟨⟨he_lt, ha⟩, hve⟩
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hve
      obtain ⟨s, hse, hv_s⟩ := hve
      have ⟨hsll, _, _, heprops⟩ := (hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha
      have hb := hsll.bounds s hse
      have he_s := (heprops s hse).1
      have hsv : s ∈ S.vSlots v := by
        rw [← hv_s]
        exact (hV.duality s hb.1 hb.2).mpr ⟨he_s.symm ▸ hse, he_s.symm ▸ ha⟩
      exact ⟨s, hsv, he_s⟩
  rw [← hset, List.toFinset_card_of_nodup hnd_e, List.length_map, hlen]

/-! ## Word-RAM procedures: `hgInit`, `hgAddEdge`, `hgAddInc` (Lemma 3.9 parts 1–2) -/

/-- Allocate and initialize an empty hypergraph store of capacities `(capV, capE, capI)` at `h`
from `Assn.tank`, returning `h + hgSpace capV capE capI`. -/
wram_def hgInit (capV, capE, capI, h) {
  hdrP := h + 13
  vDegP := h + 17
  vIncHeadP := vDegP + capV
  vMarkP := vIncHeadP + capV
  eActiveP := vMarkP + capV
  eSizeP := eActiveP + capE
  eIncHeadP := eSizeP + capE
  eMarkP := eIncHeadP + capE
  incVP := eMarkP + capE
  incEP := incVP + capI
  viPrevP := incEP + capI
  viNextP := viPrevP + capI
  eiNextP := viNextP + capI
  mem[h] := hdrP
  mem[h + 1] := vDegP
  mem[h + 2] := vIncHeadP
  mem[h + 3] := vMarkP
  mem[h + 4] := eActiveP
  mem[h + 5] := eSizeP
  mem[h + 6] := eIncHeadP
  mem[h + 7] := eMarkP
  mem[h + 8] := incVP
  mem[h + 9] := incEP
  mem[h + 10] := viPrevP
  mem[h + 11] := viNextP
  mem[h + 12] := eiNextP
  mem[hdrP + 1] := 1
  return eiNextP + capI
}

def hgInitSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (capV, capE, capI, rem) args =>
    ⨆ (h : ℕ),
      ⌜args = [capV, capE, capI, h] ∧ 1 ≤ capI ∧
        h + hgSpace capV capE capI < 2 ^ w ∧ 17 < 2 ^ w⌝ *
      Assn.tank h (hgSpace capV capE capI + rem)
  post := fun (capV, capE, capI, rem) args r =>
    ⨆ (h : ℕ),
      ⌜args = [capV, capE, capI, h] ∧ r = h + hgSpace capV capE capI⌝ *
      hgAssn (mkHGLayout h capV capE capI) (emptyHGState capV capE capI) *
      Assn.tank (h + hgSpace capV capE capI) rem

theorem hgInit_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgInit) :
    Meets w p f ((hgInitSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨capV, capE, capI, rem⟩ with hI hspace hw17
  have hsp : hgSpace capV capE capI =
      13 + (4 + (capV + (capV + (capV + (capE + (capE + (capE + (capE +
        (capI + (capI + (capI + (capI + capI)))))))))))) := by
    simp only [hgSpace]; wr_omega
  sep_apply Assn.tank_take h (hgSpace capV capE capI) rem
  have hrep : Assn.list h (List.replicate (hgSpace capV capE capI) 0) =
      Assn.list h (List.replicate (13 + (4 + (capV + (capV + (capV + (capE + (capE +
        (capE + (capE + (capI + (capI + (capI + (capI + capI))))))))))))) 0) := by
    rw [hsp]
  sep_apply hrep
  sep_apply hg_list_replicate_split h 13 _
  sep_apply hg_list_replicate_split (h + 13) 4 _
  sep_apply hg_list_replicate_split (h + 13 + 4) capV _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV) capV _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV) capV _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV) capE _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE) capE _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE + capE) capE _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE + capE + capE) capE _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE) capI _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI) capI _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI) capI _
  sep_apply hg_list_replicate_split (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI) capI capI
  have h13 : Assn.list h (List.replicate 13 0) =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) *
      (h + 5 ↦ 0) * (h + 6 ↦ 0) * (h + 7 ↦ 0) * (h + 8 ↦ 0) * (h + 9 ↦ 0) *
      (h + 10 ↦ 0) * (h + 11 ↦ 0) * (h + 12 ↦ 0) := by
    simpa [List.replicate_succ, List.replicate_zero] using hg_list_thirteen h 0 0 0 0 0 0 0 0 0 0 0 0 0
  have h4 : Assn.list (h + 13) (List.replicate 4 0) =
      (h + 13 ↦ 0) * (h + 13 + 1 ↦ 0) * (h + 13 + 2 ↦ 0) * (h + 13 + 3 ↦ 0) := by
    simpa [List.replicate_succ, List.replicate_zero] using hg_list_four (h + 13) 0 0 0 0
  sep_apply h13
  sep_apply h4
  have hsp_lt : h + 13 + 4 + 3 * capV + 4 * capE + 5 * capI < 2 ^ w := by
    simp only [hgSpace] at hspace; wr_omega
  -- Step through the 27 straight-line instructions, then assemble `hgAssn`.
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hdesc_eq :
      (h ↦ h + 13) * (h + 1 ↦ h + 17) * (h + 2 ↦ h + 17 + capV) * (h + 3 ↦ h + 17 + capV + capV) *
      (h + 4 ↦ h + 17 + capV + capV + capV) *
      (h + 5 ↦ h + 17 + capV + capV + capV + capE) *
      (h + 6 ↦ h + 17 + capV + capV + capV + capE + capE) *
      (h + 7 ↦ h + 17 + capV + capV + capV + capE + capE + capE) *
      (h + 8 ↦ h + 17 + capV + capV + capV + capE + capE + capE + capE) *
      (h + 9 ↦ h + 17 + capV + capV + capV + capE + capE + capE + capE + capI) *
      (h + 10 ↦ h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI) *
      (h + 11 ↦ h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI) *
      (h + 12 ↦ h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI + capI) =
      Assn.list (mkHGLayout h capV capE capI).descP (mkHGLayout h capV capE capI).descList := by
    unfold mkHGLayout HGLayout.descList
    rw [hg_list_thirteen]
    have h1 : h + 17 + capV + capV = h + 17 + 2 * capV := by wr_omega
    have h2 : h + 17 + capV + capV + capV = h + 17 + 3 * capV := by wr_omega
    have h3 : h + 17 + capV + capV + capV + capE = h + 17 + 3 * capV + capE := by wr_omega
    have h4' : h + 17 + capV + capV + capV + capE + capE = h + 17 + 3 * capV + 2 * capE := by wr_omega
    have h5 : h + 17 + capV + capV + capV + capE + capE + capE = h + 17 + 3 * capV + 3 * capE := by wr_omega
    have h6 : h + 17 + capV + capV + capV + capE + capE + capE + capE = h + 17 + 3 * capV + 4 * capE := by wr_omega
    have h7 : h + 17 + capV + capV + capV + capE + capE + capE + capE + capI = h + 17 + 3 * capV + 4 * capE + capI := by wr_omega
    have h8 : h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI = h + 17 + 3 * capV + 4 * capE + 2 * capI := by wr_omega
    have h9 : h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI = h + 17 + 3 * capV + 4 * capE + 3 * capI := by wr_omega
    have h10 : h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI + capI = h + 17 + 3 * capV + 4 * capE + 4 * capI := by wr_omega
    rw [h10, h9, h8, h7, h6, h5, h4', h3, h2, h1]
  have hhdr_eq :
      (h + 13 ↦ 0) * (h + 13 + 1 ↦ 1) * (h + 13 + 2 ↦ 0) * (h + 13 + 3 ↦ 0) =
      Assn.list (mkHGLayout h capV capE capI).hdrP [0, 1, 0, 0] := by
    unfold mkHGLayout; rw [hg_list_four]
  sep_apply hdesc_eq
  sep_apply hhdr_eq
  have hassn :
      Assn.list (mkHGLayout h capV capE capI).descP (mkHGLayout h capV capE capI).descList *
      Assn.list (mkHGLayout h capV capE capI).hdrP [0, 1, 0, 0] *
      Assn.list (h + 13 + 4) (List.replicate capV 0) *
      Assn.list (h + 13 + 4 + capV) (List.replicate capV 0) *
      Assn.list (h + 13 + 4 + capV + capV) (List.replicate capV 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV) (List.replicate capE 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE) (List.replicate capE 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE) (List.replicate capE 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE + capE) (List.replicate capE 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE) (List.replicate capI 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI) (List.replicate capI 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI) (List.replicate capI 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI) (List.replicate capI 0) *
      Assn.list (h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI + capI) (List.replicate capI 0) =
      hgAssn (mkHGLayout h capV capE capI) (emptyHGState capV capE capI) := by
    unfold hgAssn mkHGLayout emptyHGState
    have ha1 : h + 13 + 4 = h + 17 := by wr_omega
    have ha2 : h + 13 + 4 + capV = h + 17 + capV := by wr_omega
    have ha3 : h + 13 + 4 + capV + capV = h + 17 + 2 * capV := by wr_omega
    have ha4 : h + 13 + 4 + capV + capV + capV = h + 17 + 3 * capV := by wr_omega
    have ha5 : h + 13 + 4 + capV + capV + capV + capE = h + 17 + 3 * capV + capE := by wr_omega
    have ha6 : h + 13 + 4 + capV + capV + capV + capE + capE = h + 17 + 3 * capV + 2 * capE := by wr_omega
    have ha7 : h + 13 + 4 + capV + capV + capV + capE + capE + capE = h + 17 + 3 * capV + 3 * capE := by wr_omega
    have ha8 : h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE = h + 17 + 3 * capV + 4 * capE := by wr_omega
    have ha9 : h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI = h + 17 + 3 * capV + 4 * capE + capI := by wr_omega
    have ha10 : h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI = h + 17 + 3 * capV + 4 * capE + 2 * capI := by wr_omega
    have ha11 : h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI = h + 17 + 3 * capV + 4 * capE + 3 * capI := by wr_omega
    have ha12 : h + 13 + 4 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI + capI = h + 17 + 3 * capV + 4 * capE + 4 * capI := by wr_omega
    rw [ha12, ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1]
  sep_apply hassn
  have hret : h + 17 + capV + capV + capV + capE + capE + capE + capE + capI + capI + capI + capI + capI =
      h + hgSpace capV capE capI := by simp only [hgSpace]; wr_omega
  sep_run

/-! ### Lemma 3.9, Part 1: `hgAddEdge` (`O(1)`) -/

/-- Pure state update for `hgAddEdge`: allocates hyperedge `e = S.edgeNext` with empty vertex set. -/
def HGState.addEdge (S : HGState) : HGState :=
  { S with
    edgeNext := S.edgeNext + 1
    numEdges := S.numEdges + 1
    eActive := S.eActive.set S.edgeNext 1
    eSize := S.eSize.set S.edgeNext 0
    eIncHead := S.eIncHead.set S.edgeNext 0 }

lemma HGState.addEdge_valid {S : HGState} (hV : S.Valid) (hcap : S.edgeNext < S.capE) :
    S.addEdge.Valid ∧
    S.addEdge.toHGraph.edges = insert S.edgeNext S.toHGraph.edges ∧
    S.addEdge.toHGraph.inc S.edgeNext = ∅ ∧
    ∀ e ≠ S.edgeNext, S.addEdge.toHGraph.inc e = S.toHGraph.inc e := by
  have he_ltA : S.edgeNext < S.eActive.length := by rw [hV.len_eActive]; exact hcap
  have he_ltS : S.edgeNext < S.eSize.length := by rw [hV.len_eSize]; exact hcap
  have he_ltH : S.edgeNext < S.eIncHead.length := by rw [hV.len_eIncHead]; exact hcap
  have hnot_mem : S.edgeNext ∉ S.toHGraph.edges := by rw [hV.mem_edges_iff]; wr_omega
  have heSlots_new : S.addEdge.eSlots S.edgeNext = [] := by
    unfold HGState.eSlots HGState.addEdge
    rw [hg_getD_set_self he_ltS]; rfl
  have heSlots_old : ∀ e ≠ S.edgeNext, S.addEdge.eSlots e = S.eSlots e := fun e hne => by
    unfold HGState.eSlots HGState.addEdge
    rw [hg_getD_set_ne (Ne.symm hne), hg_getD_set_ne (Ne.symm hne)]
  have hvSlots_eq : ∀ v, S.addEdge.vSlots v = S.vSlots v := fun _ => rfl
  have hedges_eq : S.addEdge.toHGraph.edges = insert S.edgeNext S.toHGraph.edges := by
    ext e
    simp only [HGState.toHGraph, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    dsimp only [HGState.addEdge]
    by_cases heq : e = S.edgeNext
    · subst heq; rw [hg_getD_set_self he_ltA]; simp
    · rw [hg_getD_set_ne (Ne.symm heq)]
      simp only [heq, false_or]
      constructor
      · rintro ⟨hlt, ha⟩; exact ⟨by wr_omega, ha⟩
      · rintro ⟨hlt, ha⟩; exact ⟨by wr_omega, ha⟩
  have hinc_new : S.addEdge.toHGraph.inc S.edgeNext = ∅ := by
    simp [HGState.toHGraph, heSlots_new]
  have hinc_old : ∀ e ≠ S.edgeNext, S.addEdge.toHGraph.inc e = S.toHGraph.inc e := fun e hne => by
    simp only [HGState.toHGraph]
    rw [heSlots_old e hne]; rfl
  refine ⟨?_, hedges_eq, hinc_new, hinc_old⟩
  refine ⟨hV.len_vDeg, hV.len_vIncHead, hV.len_vMark,
    by simp [HGState.addEdge, hV.len_eActive],
    by simp [HGState.addEdge, hV.len_eSize],
    by simp [HGState.addEdge, hV.len_eIncHead],
    hV.len_eMark, hV.len_incV, hV.len_incE, hV.len_viPrev, hV.len_viNext, hV.len_eiNext,
    hV.incNext_pos, hV.incNext_le, by dsimp only [HGState.addEdge]; wr_omega,
    hV.vMark_zero, hV.eMark_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; dsimp only [HGState.addEdge]
    by_cases h : e = S.edgeNext
    · subst h; right; exact hg_getD_set_self he_ltA
    · rw [hg_getD_set_ne (Ne.symm h)]; exact hV.eActive_bin e
  · intro e he; dsimp only [HGState.addEdge] at he ⊢
    have hne : e ≠ S.edgeNext := by wr_omega
    rw [hg_getD_set_ne (Ne.symm hne)]; exact hV.eActive_ge e (by wr_omega)
  · rw [hedges_eq, Finset.card_insert_of_notMem hnot_mem, ← hV.numEdges_eq]; rfl
  · rw [hedges_eq, Finset.sum_insert hnot_mem, hinc_new, Finset.card_empty, Nat.zero_add]
    have hsum := Finset.sum_congr rfl fun e he => by
      have hne : e ≠ S.edgeNext := fun h => hnot_mem (h ▸ he)
      exact congrArg Finset.card (hinc_old e hne)
    rw [hsum, ← hV.totalInc_eq]; rfl
  · intro v hv
    obtain ⟨hdll, hlen, hprops⟩ := hV.vDLL v hv
    refine ⟨hdll, hlen, fun s hs => ?_⟩
    have ⟨hv_s, ha_s⟩ := hprops s hs
    have hne : S.incE.getD s 0 ≠ S.edgeNext := fun heq => by
      have := hV.eActive_lt_edgeNext ha_s; wr_omega
    exact ⟨hv_s, by dsimp only [HGState.addEdge]; rw [hg_getD_set_ne (Ne.symm hne)]; exact ha_s⟩
  · intro e he
    by_cases h : e = S.edgeNext
    · subst h
      constructor
      · intro _
        rw [heSlots_new]; dsimp only [HGState.addEdge]
        rw [hg_getD_set_self he_ltS, hg_getD_set_self he_ltH]
        exact ⟨ValidSLL.nil _ _, rfl, List.nodup_nil, fun _ hm => (List.not_mem_nil hm).elim⟩
      · intro h0; dsimp only [HGState.addEdge] at h0; rw [hg_getD_set_self he_ltA] at h0; wr_omega
    · rw [heSlots_old e h]; dsimp only [HGState.addEdge]
      rw [hg_getD_set_ne (Ne.symm h), hg_getD_set_ne (Ne.symm h), hg_getD_set_ne (Ne.symm h)]
      exact hV.eSLL e he
  · intro s h1 h2
    rw [hvSlots_eq]
    have hincV_eq : S.addEdge.incV = S.incV := rfl
    have hincE_eq : S.addEdge.incE = S.incE := rfl
    rw [hincV_eq, hincE_eq]
    have h2' : s < S.incNext := h2
    by_cases h : S.incE.getD s 0 = S.edgeNext
    · rw [h, heSlots_new]
      have hnot : s ∉ S.vSlots (S.incV.getD s 0) := by
        rw [hV.duality s h1 h2', h]
        rintro ⟨_, ha⟩
        have := hV.eActive_ge S.edgeNext le_rfl; wr_omega
      simp only [hnot, List.not_mem_nil, false_and]
    · rw [heSlots_old _ h]
      dsimp only [HGState.addEdge]
      rw [hg_getD_set_ne (Ne.symm h)]
      exact hV.duality s h1 h2'

/-- **Korhonen, Lemma 3.9 (add empty hyperedge)**: allocate and return fresh hyperedge `e` in `O(1)`. -/
wram_def hgAddEdge (descP) {
  hdrP := mem[descP]
  eActiveP := mem[descP + 4]
  eSizeP := mem[descP + 5]
  eIncHeadP := mem[descP + 6]
  e := mem[hdrP]
  nE := mem[hdrP + 2]
  mem[hdrP] := e + 1
  mem[hdrP + 2] := nE + 1
  mem[eActiveP + e] := 1
  mem[eSizeP + e] := 0
  mem[eIncHeadP + e] := 0
  return e
}

def hgAddEdgeSpec (w : ℕ) : Spec (HGLayout × HGState) where
  pre := fun (L, S) args =>
    ⌜args = [L.descP] ∧ S.Valid ∧ S.edgeNext < S.capE ∧
      L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
      L.eActiveP + S.capE < 2 ^ w ∧ L.eSizeP + S.capE < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧ S.numEdges + 1 < 2 ^ w⌝ *
    hgAssn L S
  post := fun (L, S) args r =>
    ⌜args = [L.descP] ∧ r = S.edgeNext ∧ S.addEdge.Valid ∧
      S.addEdge.toHGraph.edges = insert S.edgeNext S.toHGraph.edges ∧
      S.addEdge.toHGraph.inc S.edgeNext = ∅ ∧
      ∀ e ≠ S.edgeNext, S.addEdge.toHGraph.inc e = S.toHGraph.inc e⌝ *
    hgAssn L S.addEdge

theorem hgAddEdge_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgAddEdge) :
    Meets w p f ((hgAddEdgeSpec w).withCost fun _ _ => 80) := by
  sep_enter ⟨L, S⟩ with hV hcap hdesc hhdr heA heS heH hnum
  have hres := S.addEdge_valid hV hcap
  have hlenA := hV.len_eActive
  have hlenS := hV.len_eSize
  have hlenH := hV.len_eIncHead
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen, hg_list_four]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hg_list_four L.hdrP (S.edgeNext + 1) S.incNext (S.numEdges + 1) S.totalInc).symm
  have hreasm : Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext + 1, S.incNext, S.numEdges + 1, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP (S.eActive.set S.edgeNext 1) *
      Assn.list L.eSizeP (S.eSize.set S.edgeNext 0) *
      Assn.list L.eIncHeadP (S.eIncHead.set S.edgeNext 0) *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext =
      hgAssn L S.addEdge := rfl
  sep_apply hreasm
  sep_run
  exact hres.1

/-! ### Lemma 3.9, Part 2: `hgAddInc` (`O(1)`) -/

/-- Pure state update for `hgAddInc`: adds incidence `(e, v)` at slot `s = S.incNext`. -/
def HGState.addInc (S : HGState) (e v : ℕ) : HGState :=
  let s := S.incNext
  let vOld := S.vIncHead.getD v 0
  let eOld := S.eIncHead.getD e 0
  let viPrev1 := S.viPrev.set s 0
  let viPrev2 := if vOld ≠ 0 then viPrev1.set vOld s else viPrev1
  { S with
    incNext := s + 1
    totalInc := S.totalInc + 1
    vDeg := S.vDeg.set v (S.vDeg.getD v 0 + 1)
    vIncHead := S.vIncHead.set v s
    eSize := S.eSize.set e (S.eSize.getD e 0 + 1)
    eIncHead := S.eIncHead.set e s
    incV := S.incV.set s v
    incE := S.incE.set s e
    viPrev := viPrev2
    viNext := S.viNext.set s vOld
    eiNext := S.eiNext.set s eOld }

lemma HGState.addInc_valid {S : HGState} (hV : S.Valid) {e v : ℕ}
    (he : e ∈ S.toHGraph.edges) (hv : v < S.capV) (hv_not : v ∉ S.toHGraph.inc e)
    (hcapI : S.incNext < S.capI) :
    (S.addInc e v).Valid ∧
    (S.addInc e v).toHGraph.edges = S.toHGraph.edges ∧
    (S.addInc e v).toHGraph.inc e = insert v (S.toHGraph.inc e) ∧
    ∀ e' ≠ e, (S.addInc e v).toHGraph.inc e' = S.toHGraph.inc e' := by
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  wr_set s := S.incNext
  have hs1 : 1 ≤ s := hV.incNext_pos
  have hs_ltV : s < S.incV.length := by rw [hV.len_incV]; exact hcapI
  have hs_ltE : s < S.incE.length := by rw [hV.len_incE]; exact hcapI
  have hs_ltP : s < S.viPrev.length := by rw [hV.len_viPrev]; exact hcapI
  have hs_ltN : s < S.viNext.length := by rw [hV.len_viNext]; exact hcapI
  have hs_ltEN : s < S.eiNext.length := by rw [hV.len_eiNext]; exact hcapI
  have hv_ltD : v < S.vDeg.length := by rw [hV.len_vDeg]; exact hv
  have hv_ltH : v < S.vIncHead.length := by rw [hV.len_vIncHead]; exact hv
  have he_ltS : e < S.eSize.length := by rw [hV.len_eSize]; exact he_cap
  have he_ltH : e < S.eIncHead.length := by rw [hV.len_eIncHead]; exact he_cap
  have hlenP' : (S.addInc e v).viPrev.length = S.capI := by
    dsimp only [HGState.addInc]; split_ifs <;> simp [hV.len_viPrev]
  have hvDLL_v : ValidDLL s (S.addInc e v).viPrev (S.addInc e v).viNext (s + 1) (s :: S.vSlots v) := by
    obtain ⟨hdll, _, _⟩ := hV.vDLL v hv
    have hs_not : s ∉ S.vSlots v := fun hm => (Nat.lt_irrefl s) (hdll.bounds s hm).2
    exact (hdll.mono_cap (Nat.le_succ s)).cons hs1 (Nat.lt_succ_self s) hs_ltP hs_ltN
      (by rw [hV.len_viPrev]; wr_omega) hs_not
  have hvDLL_other : ∀ v' < S.capV, v' ≠ v →
      ValidDLL (S.vIncHead.getD v' 0) (S.addInc e v).viPrev (S.addInc e v).viNext (s + 1) (S.vSlots v') := by
    intro v' hv' hne
    obtain ⟨hdll', _, hprops'⟩ := hV.vDLL v' hv'
    obtain ⟨hdll, _, hprops⟩ := hV.vDLL v hv
    refine (hdll'.mono_cap (Nat.le_succ s)).congr ?_ ?_
    · intro x hx
      have hx_ne_s : x ≠ s := ne_of_lt (hdll'.bounds x hx).2
      have hx_ne_old : x ≠ S.vIncHead.getD v 0 := by
        intro heq
        cases hvs : S.vSlots v with
        | nil =>
          have h0 : S.vIncHead.getD v 0 = 0 := by rw [hdll.head_eq, hvs]; rfl
          have := (hdll'.bounds x hx).1; wr_omega
        | cons a as =>
          have ha_eq : S.vIncHead.getD v 0 = a := by rw [hdll.head_eq, hvs]; rfl
          rw [ha_eq] at heq; subst x
          have h1 := (hprops a (hvs ▸ List.mem_cons_self ..)).1
          have h2 := (hprops' a hx).1
          exact hne (h2.symm.trans h1)
      dsimp only [HGState.addInc]
      split_ifs with h0
      · rw [hg_getD_set_ne (Ne.symm hx_ne_old), hg_getD_set_ne (Ne.symm hx_ne_s)]
      · rw [hg_getD_set_ne (Ne.symm hx_ne_s)]
    · intro x hx
      have hx_ne_s : x ≠ s := ne_of_lt (hdll'.bounds x hx).2
      dsimp only [HGState.addInc]
      rw [hg_getD_set_ne (Ne.symm hx_ne_s)]
  have hvSlots_v : (S.addInc e v).vSlots v = s :: S.vSlots v := by
    unfold HGState.vSlots
    have hdeg' : (S.addInc e v).vDeg.getD v 0 = (s :: S.vSlots v).length := by
      dsimp only [HGState.addInc]; rw [hg_getD_set_self hv_ltD, ← (hV.vDLL v hv).2.1]; rfl
    have hhd' : (S.addInc e v).vIncHead.getD v 0 = s := by
      dsimp only [HGState.addInc]; exact hg_getD_set_self hv_ltH
    rw [hdeg', hhd']; exact hvDLL_v.toValidSLL.slotWalk_eq
  have hvSlots_other : ∀ v' < S.capV, v' ≠ v → (S.addInc e v).vSlots v' = S.vSlots v' := by
    intro v' hv' hne
    unfold HGState.vSlots
    have hdeg' : (S.addInc e v).vDeg.getD v' 0 = (S.vSlots v').length := by
      dsimp only [HGState.addInc]; rw [hg_getD_set_ne (Ne.symm hne), (hV.vDLL v' hv').2.1]
    have hhd' : (S.addInc e v).vIncHead.getD v' 0 = S.vIncHead.getD v' 0 := by
      dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm hne)
    rw [hdeg', hhd']; exact (hvDLL_other v' hv' hne).toValidSLL.slotWalk_eq
  have heSLL_e : ValidSLL s (S.addInc e v).eiNext (s + 1) (s :: S.eSlots e) := by
    obtain ⟨hsll, _, _, _⟩ := (hV.eSLL e he_cap).1 ha
    have hs_not : s ∉ S.eSlots e := fun hm => (Nat.lt_irrefl s) (hsll.bounds s hm).2
    exact (hsll.mono_cap (Nat.le_succ s)).cons hs1 (Nat.lt_succ_self s) hs_ltEN hs_not
  have heSLL_other : ∀ e' < S.capE, e' ≠ e → S.eActive.getD e' 0 = 1 →
      ValidSLL (S.eIncHead.getD e' 0) (S.addInc e v).eiNext (s + 1) (S.eSlots e') := by
    intro e' he' _ ha'
    obtain ⟨hsll', _, _, _⟩ := (hV.eSLL e' he').1 ha'
    refine (hsll'.mono_cap (Nat.le_succ s)).congr_nxt fun x hx => ?_
    have hx_ne_s : x ≠ s := ne_of_lt (hsll'.bounds x hx).2
    dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm hx_ne_s)
  have heSlots_e : (S.addInc e v).eSlots e = s :: S.eSlots e := by
    unfold HGState.eSlots
    have hsz' : (S.addInc e v).eSize.getD e 0 = (s :: S.eSlots e).length := by
      dsimp only [HGState.addInc]; rw [hg_getD_set_self he_ltS, ← ((hV.eSLL e he_cap).1 ha).2.1]; rfl
    have hhd' : (S.addInc e v).eIncHead.getD e 0 = s := by
      dsimp only [HGState.addInc]; exact hg_getD_set_self he_ltH
    rw [hsz', hhd']; exact heSLL_e.slotWalk_eq
  have heSlots_other : ∀ e' < S.capE, e' ≠ e → (S.addInc e v).eSlots e' = S.eSlots e' := by
    intro e' he' hne
    rcases hV.eActive_bin e' with ha0 | ha1
    · have ⟨hsz0, _⟩ := (hV.eSLL e' he').2 ha0
      have hsz' : (S.addInc e v).eSize.getD e' 0 = 0 := by
        dsimp only [HGState.addInc]; rw [hg_getD_set_ne (Ne.symm hne), hsz0]
      unfold HGState.eSlots; rw [hsz', hsz0]; rfl
    · unfold HGState.eSlots
      have hsz' : (S.addInc e v).eSize.getD e' 0 = (S.eSlots e').length := by
        dsimp only [HGState.addInc]; rw [hg_getD_set_ne (Ne.symm hne), ((hV.eSLL e' he').1 ha1).2.1]
      have hhd' : (S.addInc e v).eIncHead.getD e' 0 = S.eIncHead.getD e' 0 := by
        dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm hne)
      rw [hsz', hhd']; exact (heSLL_other e' he' hne ha1).slotWalk_eq
  have hedges_eq : (S.addInc e v).toHGraph.edges = S.toHGraph.edges := rfl
  have hincV_old : ∀ x < s, (S.addInc e v).incV.getD x 0 = S.incV.getD x 0 := fun x hx => by
    dsimp only [HGState.addInc]; exact hg_getD_set_ne (ne_of_gt hx)
  have hincE_old : ∀ x < s, (S.addInc e v).incE.getD x 0 = S.incE.getD x 0 := fun x hx => by
    dsimp only [HGState.addInc]; exact hg_getD_set_ne (ne_of_gt hx)
  have hincV_s : (S.addInc e v).incV.getD s 0 = v := by
    dsimp only [HGState.addInc]; exact hg_getD_set_self hs_ltV
  have hincE_s : (S.addInc e v).incE.getD s 0 = e := by
    dsimp only [HGState.addInc]; exact hg_getD_set_self hs_ltE
  have hmap_e : ((S.addInc e v).eSlots e).map (fun x => (S.addInc e v).incV.getD x 0) =
      v :: (S.eSlots e).map (fun x => S.incV.getD x 0) := by
    rw [heSlots_e, List.map_cons, hincV_s]
    congr 1
    refine List.map_congr_left fun x hx => hincV_old x (((hV.eSLL e he_cap).1 ha).1.bounds x hx).2
  have hinc_e : (S.addInc e v).toHGraph.inc e = insert v (S.toHGraph.inc e) := by
    simp only [HGState.toHGraph, hmap_e, List.toFinset_cons]
  have hinc_other : ∀ e' ≠ e, (S.addInc e v).toHGraph.inc e' = S.toHGraph.inc e' := by
    intro e' hne
    by_cases hlt : e' < S.capE
    · simp only [HGState.toHGraph]
      rw [heSlots_other e' hlt hne]
      rcases hV.eActive_bin e' with ha0 | ha1
      · have hsz0 := ((hV.eSLL e' hlt).2 ha0).1
        unfold HGState.eSlots; rw [hsz0]; rfl
      · congr 1
        refine List.map_congr_left fun x hx =>
          hincV_old x (((hV.eSLL e' hlt).1 ha1).1.bounds x hx).2
    · have hsz0 : S.eSize.getD e' 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hV.len_eSize]; wr_omega)]; rfl
      have hsz0' : (S.addInc e v).eSize.getD e' 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [HGState.addInc, hV.len_eSize]; wr_omega)]; rfl
      unfold HGState.toHGraph HGState.eSlots; dsimp only; rw [hsz0', hsz0]; rfl
  refine ⟨?_, hedges_eq, hinc_e, hinc_other⟩
  refine ⟨by simp [HGState.addInc, hV.len_vDeg],
    by simp [HGState.addInc, hV.len_vIncHead], hV.len_vMark,
    hV.len_eActive, by simp [HGState.addInc, hV.len_eSize],
    by simp [HGState.addInc, hV.len_eIncHead], hV.len_eMark,
    by simp [HGState.addInc, hV.len_incV],
    by simp [HGState.addInc, hV.len_incE],
    hlenP', by simp [HGState.addInc, hV.len_viNext],
    by simp [HGState.addInc, hV.len_eiNext],
    by dsimp only [HGState.addInc]; wr_omega, by dsimp only [HGState.addInc]; wr_omega,
    hV.edgeNext_le, hV.vMark_zero, hV.eMark_zero,
    hV.eActive_bin, hV.eActive_ge, hV.numEdges_eq, ?_, ?_, ?_, ?_⟩
  · -- `totalInc_eq`
    rw [hedges_eq, ← Finset.add_sum_erase _ _ he, hinc_e, Finset.card_insert_of_notMem hv_not]
    have hsum_eq : ∑ x ∈ S.toHGraph.edges.erase e, ((S.addInc e v).toHGraph.inc x).card =
        ∑ x ∈ S.toHGraph.edges.erase e, (S.toHGraph.inc x).card :=
      Finset.sum_congr rfl fun x hx => by rw [hinc_other x (Finset.mem_erase.mp hx).1]
    rw [hsum_eq]
    have htot := hV.totalInc_eq
    rw [← Finset.add_sum_erase _ _ he] at htot
    dsimp only [HGState.addInc]; wr_omega
  · -- `vDLL`
    intro v' hv'
    by_cases heqv : v' = v
    · subst heqv
      rw [hvSlots_v]
      have hhd' : (S.addInc e v').vIncHead.getD v' 0 = s := by
        dsimp only [HGState.addInc]; exact hg_getD_set_self hv_ltH
      have hdeg' : (S.addInc e v').vDeg.getD v' 0 = S.vDeg.getD v' 0 + 1 := by
        dsimp only [HGState.addInc]; exact hg_getD_set_self hv_ltD
      rw [hhd', hdeg']
      refine ⟨hvDLL_v, by simp [(hV.vDLL v' hv').2.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hincV_s, by rw [hincE_s]; exact ha⟩
      · have hlt := ((hV.vDLL v' hv').1.bounds x hx).2
        rw [hincV_old x hlt, hincE_old x hlt]
        exact (hV.vDLL v' hv').2.2 x hx
    · rw [hvSlots_other v' hv' heqv]
      have hhd' : (S.addInc e v).vIncHead.getD v' 0 = S.vIncHead.getD v' 0 := by
        dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm heqv)
      have hdeg' : (S.addInc e v).vDeg.getD v' 0 = S.vDeg.getD v' 0 := by
        dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm heqv)
      rw [hhd', hdeg']
      refine ⟨hvDLL_other v' hv' heqv, (hV.vDLL v' hv').2.1, fun x hx => ?_⟩
      have hlt := ((hV.vDLL v' hv').1.bounds x hx).2
      rw [hincV_old x hlt, hincE_old x hlt]
      exact (hV.vDLL v' hv').2.2 x hx
  · -- `eSLL`
    intro e' he'
    by_cases heqe : e' = e
    · subst heqe
      constructor
      · intro _
        rw [heSlots_e]
        have hhd' : (S.addInc e' v).eIncHead.getD e' 0 = s := by
          dsimp only [HGState.addInc]; exact hg_getD_set_self he_ltH
        have hsz' : (S.addInc e' v).eSize.getD e' 0 = S.eSize.getD e' 0 + 1 := by
          dsimp only [HGState.addInc]; exact hg_getD_set_self he_ltS
        rw [hhd', hsz']
        refine ⟨heSLL_e, by simp [((hV.eSLL e' he').1 ha).2.1], ?_, fun x hx => ?_⟩
        · rw [← heSlots_e, hmap_e]
          refine List.nodup_cons.mpr ⟨?_, ((hV.eSLL e' he').1 ha).2.2.1⟩
          intro hmem; exact hv_not (List.mem_toFinset.mpr hmem)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hincE_s, by rw [hincV_s]; exact hv⟩
          · have hlt := (((hV.eSLL e' he').1 ha).1.bounds x hx).2
            rw [hincE_old x hlt, hincV_old x hlt]
            exact ((hV.eSLL e' he').1 ha).2.2.2 x hx
      · intro h0; change S.eActive.getD e' 0 = 0 at h0; wr_omega
    · rw [heSlots_other e' he' heqe]
      have hhd' : (S.addInc e v).eIncHead.getD e' 0 = S.eIncHead.getD e' 0 := by
        dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm heqe)
      have hsz' : (S.addInc e v).eSize.getD e' 0 = S.eSize.getD e' 0 := by
        dsimp only [HGState.addInc]; exact hg_getD_set_ne (Ne.symm heqe)
      rw [hhd', hsz']
      refine ⟨fun ha' => ?_, (hV.eSLL e' he').2⟩
      refine ⟨heSLL_other e' he' heqe ha', ((hV.eSLL e' he').1 ha').2.1, ?_, fun x hx => ?_⟩
      · have heqm : (S.eSlots e').map (fun x => (S.addInc e v).incV.getD x 0) =
            (S.eSlots e').map (fun x => S.incV.getD x 0) :=
          List.map_congr_left fun x hx => hincV_old x (((hV.eSLL e' he').1 ha').1.bounds x hx).2
        rw [heqm]; exact ((hV.eSLL e' he').1 ha').2.2.1
      · have hlt := (((hV.eSLL e' he').1 ha').1.bounds x hx).2
        rw [hincE_old x hlt, hincV_old x hlt]
        exact ((hV.eSLL e' he').1 ha').2.2.2 x hx
  · -- `duality`
    intro x hx1 hx2
    dsimp only [HGState.addInc] at hx2
    by_cases hxs : x = s
    · subst hxs
      rw [hincV_s, hincE_s, hvSlots_v, heSlots_e]
      dsimp only [HGState.addInc]
      simp only [List.mem_cons_self, ha, and_self]
    · have hlt : x < s := by wr_omega
      rw [hincV_old x hlt, hincE_old x hlt]
      have hiff_v : x ∈ (S.addInc e v).vSlots (S.incV.getD x 0) ↔ x ∈ S.vSlots (S.incV.getD x 0) := by
        by_cases hvx : S.incV.getD x 0 = v
        · rw [hvx, hvSlots_v, List.mem_cons]; simp [hxs]
        · by_cases hvlt : S.incV.getD x 0 < S.capV
          · rw [hvSlots_other _ hvlt hvx]
          · have h0 : S.vDeg.getD (S.incV.getD x 0) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hV.len_vDeg]; wr_omega)]; rfl
            have h0' : (S.addInc e v).vDeg.getD (S.incV.getD x 0) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp only [HGState.addInc]; rw [List.length_set, hV.len_vDeg]; wr_omega)]; rfl
            unfold HGState.vSlots; rw [h0', h0]; rfl
      have hiff_e : x ∈ (S.addInc e v).eSlots (S.incE.getD x 0) ↔ x ∈ S.eSlots (S.incE.getD x 0) := by
        by_cases hex : S.incE.getD x 0 = e
        · rw [hex, heSlots_e, List.mem_cons]; simp [hxs]
        · by_cases helt : S.incE.getD x 0 < S.capE
          · rw [heSlots_other _ helt hex]
          · have h0 : S.eSize.getD (S.incE.getD x 0) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hV.len_eSize]; wr_omega)]; rfl
            have h0' : (S.addInc e v).eSize.getD (S.incE.getD x 0) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp only [HGState.addInc]; rw [List.length_set, hV.len_eSize]; wr_omega)]; rfl
            unfold HGState.eSlots; rw [h0', h0]; rfl
      rw [hiff_v, hiff_e]
      exact hV.duality x hx1 hlt

/-- **Korhonen, Lemma 3.9 (add vertex to hyperedge)**: add `v ∉ V(e)` to active hyperedge `e` in `O(1)`. -/
wram_def hgAddInc (descP, e, v) {
  hdrP := mem[descP]
  vDegP := mem[descP + 1]
  vIncHeadP := mem[descP + 2]
  eSizeP := mem[descP + 5]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  incEP := mem[descP + 9]
  viPrevP := mem[descP + 10]
  viNextP := mem[descP + 11]
  eiNextP := mem[descP + 12]
  s := mem[hdrP + 1]
  tot := mem[hdrP + 3]
  mem[hdrP + 1] := s + 1
  mem[hdrP + 3] := tot + 1
  mem[incVP + s] := v
  mem[incEP + s] := e
  vOld := mem[vIncHeadP + v]
  mem[viPrevP + s] := 0
  mem[viNextP + s] := vOld
  if 0 < vOld {
    mem[viPrevP + vOld] := s
  }
  mem[vIncHeadP + v] := s
  d := mem[vDegP + v]
  mem[vDegP + v] := d + 1
  eOld := mem[eIncHeadP + e]
  mem[eiNextP + s] := eOld
  mem[eIncHeadP + e] := s
  sz := mem[eSizeP + e]
  mem[eSizeP + e] := sz + 1
  return s
}

def hgAddIncSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × ℕ) where
  pre := fun (L, S, e, v) args =>
    ⌜args = [L.descP, e, v] ∧ S.Valid ∧
      e ∈ S.toHGraph.edges ∧ v < S.capV ∧ v ∉ S.toHGraph.inc e ∧
      S.incNext < S.capI ∧
      L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
      L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧
      L.eSizeP + S.capE < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
      L.incVP + S.capI < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
      L.viPrevP + S.capI < 2 ^ w ∧ L.viNextP + S.capI < 2 ^ w ∧
      L.eiNextP + S.capI < 2 ^ w ∧
      S.totalInc + 1 < 2 ^ w ∧ S.vDeg.getD v 0 + 1 < 2 ^ w ∧
      S.eSize.getD e 0 + 1 < 2 ^ w⌝ *
    hgAssn L S
  post := fun (L, S, e, v) args r =>
    ⌜args = [L.descP, e, v] ∧ r = S.incNext ∧ (S.addInc e v).Valid ∧
      (S.addInc e v).toHGraph.edges = S.toHGraph.edges ∧
      (S.addInc e v).toHGraph.inc e = insert v (S.toHGraph.inc e) ∧
      ∀ e' ≠ e, (S.addInc e v).toHGraph.inc e' = S.toHGraph.inc e'⌝ *
    hgAssn L (S.addInc e v)

theorem hgAddInc_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgAddInc) :
    Meets w p f ((hgAddIncSpec w).withCost fun _ _ => 200) := by
  sep_enter ⟨L, S, e, v⟩ with hV he hv hv_not hcapI hdesc hhdr hvD hvH heS heH hiV hiE hviP hviN heiN htot hdv hse
  have hres := S.addInc_valid hV he hv hv_not hcapI
  have he_lt := (hV.mem_edges_iff.mp he).1
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have hlen_vD := hV.len_vDeg
  have hlen_vH := hV.len_vIncHead
  have hlen_eS := hV.len_eSize
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_iE := hV.len_incE
  have hlen_viP := hV.len_viPrev
  have hlen_viN := hV.len_viNext
  have hlen_eiN := hV.len_eiNext
  have hvOld_lt : S.vIncHead.getD v 0 < S.capI := by
    obtain ⟨hdll, _, _⟩ := hV.vDLL v hv
    cases hvs : S.vSlots v with
    | nil =>
      have : S.vIncHead.getD v 0 = 0 := by rw [hdll.head_eq, hvs]; rfl
      wr_omega
    | cons a as =>
      have : S.vIncHead.getD v 0 = a := by rw [hdll.head_eq, hvs]; rfl
      rw [this]
      exact lt_of_lt_of_le (hdll.bounds a (hvs ▸ List.mem_cons_self ..)).2 hV.incNext_le
  have hvH_g : S.vIncHead[v]'(by wr_omega) = S.vIncHead.getD v 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have hvD_g : S.vDeg[v]'(by wr_omega) = S.vDeg.getD v 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have heS_g : S.eSize[e]'(by wr_omega) = S.eSize.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen, hg_list_four]
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [hvH_g] at hvOld
  sep_step -- if 0 < vOld
  · sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    rw [hvD_g] at hd; rw [heH_g] at heOld; rw [heS_g] at hsz
    have hviP_eq : ((S.viPrev.set S.incNext 0).set (S.vIncHead.getD v 0) S.incNext) =
        (S.addInc e v).viPrev := by
      dsimp only [HGState.addInc]; rw [ite_eq_left (by wr_omega : S.vIncHead.getD v 0 ≠ 0)]
    sep_apply (congrArg (Assn.list L.viPrevP) hviP_eq)
    sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
      L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
    sep_apply (hg_list_four L.hdrP S.edgeNext (S.incNext + 1) S.numEdges (S.totalInc + 1)).symm
    subst hvOld hd heOld hsz
    have hreasm : Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext + 1, S.numEdges, S.totalInc + 1] *
        Assn.list L.vDegP (S.vDeg.set v (S.vDeg.getD v 0 + 1)) *
        Assn.list L.vIncHeadP (S.vIncHead.set v S.incNext) *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP (S.eSize.set e (S.eSize.getD e 0 + 1)) *
        Assn.list L.eIncHeadP (S.eIncHead.set e S.incNext) *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP (S.incV.set S.incNext v) *
        Assn.list L.incEP (S.incE.set S.incNext e) * Assn.list L.viPrevP (S.addInc e v).viPrev *
        Assn.list L.viNextP (S.viNext.set S.incNext (S.vIncHead.getD v 0)) *
        Assn.list L.eiNextP (S.eiNext.set S.incNext (S.eIncHead.getD e 0)) =
        hgAssn L (S.addInc e v) := rfl
    sep_apply hreasm
    sep_run
    exact hres.1
  · sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    rw [hvD_g] at hd; rw [heH_g] at heOld; rw [heS_g] at hsz
    have hviP_eq : S.viPrev.set S.incNext 0 = (S.addInc e v).viPrev := by
      dsimp only [HGState.addInc]; rw [ite_eq_right (by wr_omega : ¬ S.vIncHead.getD v 0 ≠ 0)]
    sep_apply (congrArg (Assn.list L.viPrevP) hviP_eq)
    sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
      L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
    sep_apply (hg_list_four L.hdrP S.edgeNext (S.incNext + 1) S.numEdges (S.totalInc + 1)).symm
    subst hvOld hd heOld hsz
    have hreasm : Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext + 1, S.numEdges, S.totalInc + 1] *
        Assn.list L.vDegP (S.vDeg.set v (S.vDeg.getD v 0 + 1)) *
        Assn.list L.vIncHeadP (S.vIncHead.set v S.incNext) *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP (S.eSize.set e (S.eSize.getD e 0 + 1)) *
        Assn.list L.eIncHeadP (S.eIncHead.set e S.incNext) *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP (S.incV.set S.incNext v) *
        Assn.list L.incEP (S.incE.set S.incNext e) * Assn.list L.viPrevP (S.addInc e v).viPrev *
        Assn.list L.viNextP (S.viNext.set S.incNext (S.vIncHead.getD v 0)) *
        Assn.list L.eiNextP (S.eiNext.set S.incNext (S.eIncHead.getD e 0)) =
        hgAssn L (S.addInc e v) := rfl
    sep_apply hreasm
    sep_run
    exact hres.1

end MinorDecomp
