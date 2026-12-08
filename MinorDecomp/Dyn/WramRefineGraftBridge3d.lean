module

public import MinorDecomp.Dyn.WramRefineGraftBridge3c
public import MinorDecomp.Dyn.WramRefineGraftTree2b

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3b Pure Semantic Bridge (Part 1): `RefGraftLTreeFlat` & Heap Trees (`WramRefineGraftBridge3d`)

Defines `LTree.map` and `RefGraftLTreeFlat` (with `frame` and `reparent` lemmas) and proves
`refGraftLtBalRes_realizes` (exact realization of `refGraftHeapLTree` by `ltBalStep` /
`refGraftLtBalRes` on `Finset.Ico base (base + (leaves.length - 1))`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open scoped Classical

/-! ## Section 1: `LTree.map` and `RefGraftLTreeFlat` -/

section RefGraftLTreeFlatSec

/-- Functorial map on leaf labels of an `LTree`. -/
def LTree.map {α β : Type*} (f : α → β) : LTree α → LTree β
  | .leaf a => .leaf (f a)
  | .unary t => .unary (t.map f)
  | .binary l r => .binary (l.map f) (r.map f)

lemma LTree.leaves_map {α β : Type*} (f : α → β) : ∀ t : LTree α, (t.map f).leaves = t.leaves.map f
  | .leaf _ => rfl
  | .unary t => t.leaves_map f
  | .binary l r => by simp [LTree.map, LTree.leaves, l.leaves_map f, r.leaves_map f]

lemma refGraftHeapLTreeGo_map {α β : Type*} (f : α → β) (xs : List α) :
    ∀ (i : ℕ) (hi : i < 2 * xs.length - 1),
      (refGraftHeapLTreeGo xs i hi).map f =
        refGraftHeapLTreeGo (xs.map f) i (by rw [List.length_map]; exact hi) := by
  intro i
  induction d : 2 * xs.length - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    rw [refGraftHeapLTreeGo, refGraftHeapLTreeGo]
    simp only [List.length_map]
    split_ifs with h
    · dsimp only [LTree.map]
      rw [ih _ (by wr_omega) _ rfl _, ih _ (by wr_omega) _ rfl _]
    · simp only [LTree.map, List.getElem_map]

lemma refGraftHeapLTree_map {α β : Type*} (f : α → β) (xs : List α) (hne : xs ≠ []) :
    (refGraftHeapLTree xs hne).map f =
      refGraftHeapLTree (xs.map f) (by simp [hne]) :=
  refGraftHeapLTreeGo_map f xs 0 _

lemma refGraftJoinSpine_map {α β : Type*} (f : α → β) :
    ∀ (ts : List (LTree α)) (hne : ts ≠ []),
      (refGraftJoinSpine ts hne).map f =
        refGraftJoinSpine (ts.map (LTree.map f)) (by simp [hne])
  | [t], _ => rfl
  | t :: t2 :: rest, _ => by
    dsimp only [refGraftJoinSpine, List.map, LTree.map]
    congr 1
    exact refGraftJoinSpine_map f (t2 :: rest) (List.cons_ne_nil t2 rest)

/-- Flat-array realization of a `NoUnary` `LTree ℕ` (whose leaves are pre-existing local node IDs
`< localCap`) inside `(parL, leftL, rightL)` with root `root`, expected root parent `expPar`,
and exact set of internal nodes `ints`. -/
def RefGraftLTreeFlat (localCap : ℕ) (parL leftL rightL : List ℕ) :
    LTree ℕ → ℕ → ℕ → Finset ℕ → Prop
  | .leaf r, root, expPar, ints =>
    root = r ∧ r < localCap ∧ ints = ∅ ∧ parL.getD r localCap = expPar
  | .unary _, _, _, _ => False
  | .binary l r, root, expPar, ints =>
    ∃ rl rr intsL intsR,
      root < localCap ∧
      parL.getD root localCap = expPar ∧
      leftL.getD root localCap = rl ∧
      rightL.getD root localCap = rr ∧
      rl ≠ rr ∧
      root ∉ intsL ∧ root ∉ intsR ∧ Disjoint intsL intsR ∧
      ints = insert root (intsL ∪ intsR) ∧
      RefGraftLTreeFlat localCap parL leftL rightL l rl root intsL ∧
      RefGraftLTreeFlat localCap parL leftL rightL r rr root intsR

lemma RefGraftLTreeFlat.root_lt {localCap : ℕ} {parL leftL rightL : List ℕ}
    {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ}
    (h : RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints) :
    root < localCap := by
  cases t with
  | leaf r => exact h.1 ▸ h.2.1
  | unary _ => exact h.elim
  | binary l r => rcases h with ⟨_, _, _, _, hlt, _⟩; exact hlt

lemma RefGraftLTreeFlat.root_par {localCap : ℕ} {parL leftL rightL : List ℕ}
    {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ}
    (h : RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints) :
    parL.getD root localCap = expPar := by
  cases t with
  | leaf r => rcases h with ⟨rfl, _, _, hp⟩; exact hp
  | unary _ => exact h.elim
  | binary l r => rcases h with ⟨_, _, _, _, _, hp, _⟩; exact hp

lemma RefGraftLTreeFlat.root_mem_or_leaf {localCap : ℕ} {parL leftL rightL : List ℕ}
    {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ}
    (h : RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints) :
    root ∈ ints ∨ root ∈ t.leaves := by
  cases t with
  | leaf r => rcases h with ⟨rfl, _⟩; right; simp [LTree.leaves]
  | unary _ => exact h.elim
  | binary l r =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hints, _⟩
    left; rw [hints]; exact Finset.mem_insert_self ..

lemma RefGraftLTreeFlat.ints_lt {localCap : ℕ} {parL leftL rightL : List ℕ}
    {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ}
    (h : RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints) :
    ∀ u ∈ ints, u < localCap := by
  induction t generalizing root expPar ints with
  | leaf r => rcases h with ⟨_, _, rfl, _⟩; intro u hu; simp at hu
  | unary _ => exact h.elim
  | binary l r ihl ihr =>
    rcases h with ⟨rl, rr, intsL, intsR, hrt, _, _, _, _, _, _, _, rfl, hl, hr⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hrt
    · rcases Finset.mem_union.mp hu' with huL | huR
      · exact ihl hl u huL
      · exact ihr hr u huR

lemma RefGraftLTreeFlat.leaves_lt {localCap : ℕ} {parL leftL rightL : List ℕ}
    {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ}
    (h : RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints) :
    ∀ x ∈ t.leaves, x < localCap := by
  induction t generalizing root expPar ints with
  | leaf r => rcases h with ⟨_, hlt, _⟩; intro x hx; simp [LTree.leaves] at hx; subst hx; exact hlt
  | unary _ => exact h.elim
  | binary l r ihl ihr =>
    rcases h with ⟨rl, rr, intsL, intsR, _, _, _, _, _, _, _, _, _, hl, hr⟩
    intro x hx
    simp only [LTree.leaves, List.mem_append] at hx
    rcases hx with hxL | hxR
    · exact ihl hl x hxL
    · exact ihr hr x hxR

/-- Frame lemma: modifying `parL` outside `ints ∪ t.leaves` and `leftL`/`rightL` outside `ints`
preserves `RefGraftLTreeFlat`. -/
lemma RefGraftLTreeFlat.frame {localCap : ℕ} {par1 left1 right1 par2 left2 right2 : List ℕ}
    {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ}
    (h : RefGraftLTreeFlat localCap par1 left1 right1 t root expPar ints)
    (hpar : ∀ u, u ∈ ints ∨ u ∈ t.leaves → par2.getD u localCap = par1.getD u localCap)
    (hleft : ∀ u ∈ ints, left2.getD u localCap = left1.getD u localCap)
    (hright : ∀ u ∈ ints, right2.getD u localCap = right1.getD u localCap) :
    RefGraftLTreeFlat localCap par2 left2 right2 t root expPar ints := by
  induction t generalizing root expPar ints with
  | leaf r =>
    rcases h with ⟨rfl, hlt, rfl, hp⟩
    exact ⟨rfl, hlt, rfl, (hpar root (Or.inr (by simp [LTree.leaves]))).trans hp⟩
  | unary _ => exact h.elim
  | binary l r ihl ihr =>
    rcases h with ⟨rl, rr, intsL, intsR, hrt, hp, hl, hr, hne, hniL, hniR, hdisj, rfl, hL, hR⟩
    have hrt_mem : root ∈ insert root (intsL ∪ intsR) := Finset.mem_insert_self ..
    refine ⟨rl, rr, intsL, intsR, hrt,
      (hpar root (Or.inl hrt_mem)).trans hp,
      (hleft root hrt_mem).trans hl,
      (hright root hrt_mem).trans hr,
      hne, hniL, hniR, hdisj, rfl, ?_, ?_⟩
    · refine ihl hL (fun u hu => hpar u ?_)
        (fun u hu => hleft u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)))
        (fun u hu => hright u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)))
      rcases hu with huI | huL
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ huI))
      · exact Or.inr (by simp [LTree.leaves, huL])
    · refine ihr hR (fun u hu => hpar u ?_)
        (fun u hu => hleft u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)))
        (fun u hu => hright u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)))
      rcases hu with huI | huR
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ huI))
      · exact Or.inr (by simp [LTree.leaves, huR])

/-- Reparenting the root `root` in `parL` (when `ints` and `t.leaves` are disjoint) updates
`expPar` to `newPar`. -/
lemma RefGraftLTreeFlat.reparent {localCap : ℕ} {parL leftL rightL : List ℕ}
    {t : LTree ℕ} {root expPar newPar : ℕ} {ints : Finset ℕ}
    (hpL : parL.length = localCap)
    (h : RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints)
    (hdisj_il : ∀ u ∈ ints, u ∉ t.leaves) :
    RefGraftLTreeFlat localCap (parL.set root newPar) leftL rightL t root newPar ints := by
  cases t with
  | leaf r =>
    rcases h with ⟨rfl, hlt, rfl, _⟩
    refine ⟨rfl, hlt, rfl, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hlt), List.getElem_set_self]
  | unary _ => exact h.elim
  | binary l r =>
    rcases h with ⟨rl, rr, intsL, intsR, hrt, _, hl, hr, hne, hniL, hniR, hdisj, rfl, hL, hR⟩
    have hrt_notL : root ∉ l.leaves := fun hm => hdisj_il root (Finset.mem_insert_self ..) (by simp [LTree.leaves, hm])
    have hrt_notR : root ∉ r.leaves := fun hm => hdisj_il root (Finset.mem_insert_self ..) (by simp [LTree.leaves, hm])
    have hpar_root : (parL.set root newPar).getD root localCap = newPar := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hrt), List.getElem_set_self]
    have hpar_ne : ∀ u, u ≠ root → u < localCap → (parL.set root newPar).getD u localCap = parL.getD u localCap :=
      fun u hne' hult => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hult),
          List.getElem_set_ne hne'.symm, ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hult)]
    refine ⟨rl, rr, intsL, intsR, hrt, hpar_root, hl, hr, hne, hniL, hniR, hdisj, rfl, ?_, ?_⟩
    · refine hL.frame (fun u hu => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      rcases hu with huI | huL
      · exact hpar_ne u (fun he => hniL (he ▸ huI)) (hL.ints_lt u huI)
      · exact hpar_ne u (fun he => hrt_notL (he ▸ huL)) (hL.leaves_lt u huL)
    · refine hR.frame (fun u hu => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      rcases hu with huI | huR
      · exact hpar_ne u (fun he => hniR (he ▸ huI)) (hR.ints_lt u huI)
      · exact hpar_ne u (fun he => hrt_notR (he ▸ huR)) (hR.leaves_lt u huR)

end RefGraftLTreeFlatSec

/-! ## Section 2: `ltBalStep` & `refGraftLtBalRes` Realization of `refGraftHeapLTree` -/

section RefGraftHeapBridge

/-- Exact set of internal nodes allocated in the heap subtree rooted at index `i` of a
`len`-leaf complete binary heap with base `base`. -/
private def heapSubInts (len base : ℕ) (i : ℕ) : Finset ℕ :=
  let nInt := len - 1
  if i < nInt then
    insert (base + i) (heapSubInts len base (2 * i + 1) ∪ heapSubInts len base (2 * i + 2))
  else
    ∅
termination_by 2 * len - 1 - i

private lemma heapSubInts_subset_Ico (len base : ℕ) :
    ∀ i, heapSubInts len base i ⊆ Finset.Ico (base + i) (base + (len - 1)) := by
  intro i
  induction d : 2 * len - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [heapSubInts]
    split_ifs with h
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_Ico.mpr ⟨le_rfl, by wr_omega⟩
      · rcases Finset.mem_union.mp hu' with hu1 | hu2
        · have := Finset.mem_Ico.mp (ih _ (by wr_omega) _ rfl hu1)
          exact Finset.mem_Ico.mpr ⟨by wr_omega, this.2⟩
        · have := Finset.mem_Ico.mp (ih _ (by wr_omega) _ rfl hu2)
          exact Finset.mem_Ico.mpr ⟨by wr_omega, this.2⟩
    · exact Finset.empty_subset _

private lemma heapSubInts_mem_iff (len base : ℕ) :
    ∀ (i u : ℕ), u ∈ heapSubInts len base i ↔
      ∃ j < len - 1, u = base + j ∧ ∃ d : ℕ, (j + 1) / 2 ^ d = i + 1 := by
  intro i
  induction d : 2 * len - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro u
    rw [heapSubInts]
    split_ifs with h
    · rw [Finset.mem_insert, Finset.mem_union, ih _ (by wr_omega) _ rfl, ih _ (by wr_omega) _ rfl]
      constructor
      · rintro (rfl | ⟨j, hj, rfl, k, hk⟩ | ⟨j, hj, rfl, k, hk⟩)
        · exact ⟨i, h, rfl, 0, by simp⟩
        · refine ⟨j, hj, rfl, k + 1, ?_⟩
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk]; wr_omega
        · refine ⟨j, hj, rfl, k + 1, ?_⟩
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk]; wr_omega
      · rintro ⟨j, hj, rfl, k, hk⟩
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.div_one] at hk
          left; congr 1; wr_omega
        | succ k =>
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hk
          wr_set q := (j + 1) / 2 ^ k
          have hq : q / 2 = i + 1 := hk
          by_cases hpar : q % 2 = 0
          · right; left; exact ⟨j, hj, rfl, k, by wr_omega⟩
          · right; right; exact ⟨j, hj, rfl, k, by wr_omega⟩
    · constructor
      · intro hu; simp at hu
      · rintro ⟨j, hj, _, k, hk⟩
        have hle : (j + 1) / 2 ^ k ≤ j + 1 := Nat.div_le_self _ _
        wr_omega

private lemma heapSubInts_disjoint_children (len base i : ℕ) :
    Disjoint (heapSubInts len base (2 * i + 1)) (heapSubInts len base (2 * i + 2)) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨j1, _, rfl, k1, hk1⟩ := (heapSubInts_mem_iff len base (2 * i + 1) u).mp hu1
  obtain ⟨j2, _, heq, k2, hk2⟩ := (heapSubInts_mem_iff len base (2 * i + 2) (base + j1)).mp hu2
  have hj : j1 = j2 := Nat.add_left_cancel heq
  subst hj
  have h1 : (j1 + 1) / 2 ^ k1 = 2 * i + 2 := hk1
  have h2 : (j1 + 1) / 2 ^ k2 = 2 * i + 3 := hk2
  have hne : k1 ≠ k2 := fun he => by rw [he] at h1; wr_omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : (j1 + 1) / 2 ^ k2 = ((j1 + 1) / 2 ^ k1) / 2 ^ (k2 - k1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [h1, h2] at hdiv
    have h2ge : 2 ≤ 2 ^ (k2 - k1) := by
      have : 1 ≤ k2 - k1 := by wr_omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k2 - k1) := Nat.pow_le_pow_right (by decide) this
    have hle : (2 * i + 2) / 2 ^ (k2 - k1) ≤ (2 * i + 2) / 2 := Nat.div_le_div_left h2ge (by decide)
    wr_omega
  · have hdiv : (j1 + 1) / 2 ^ k1 = ((j1 + 1) / 2 ^ k2) / 2 ^ (k1 - k2) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    rw [h1, h2] at hdiv
    have h2ge : 2 ≤ 2 ^ (k1 - k2) := by
      have : 1 ≤ k1 - k2 := by wr_omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k1 - k2) := Nat.pow_le_pow_right (by decide) this
    have hle : (2 * i + 3) / 2 ^ (k1 - k2) ≤ (2 * i + 3) / 2 := Nat.div_le_div_left h2ge (by decide)
    wr_omega

private lemma heapSubInts_zero (len base : ℕ) :
    heapSubInts len base 0 = Finset.Ico base (base + (len - 1)) := by
  ext u
  rw [heapSubInts_mem_iff, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl, _⟩; wr_omega
  · rintro ⟨h1, h2⟩
    refine ⟨u - base, by wr_omega, by wr_omega, Nat.log 2 (u - base + 1), ?_⟩
    have hpos : 0 < u - base + 1 := Nat.succ_pos _
    have hlo : 2 ^ Nat.log 2 (u - base + 1) ≤ u - base + 1 := Nat.pow_log_le_self 2 (by wr_omega)
    have hhi : u - base + 1 < 2 ^ (Nat.log 2 (u - base + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.pow_succ] at hhi
    have hge1 : 1 ≤ (u - base + 1) / 2 ^ Nat.log 2 (u - base + 1) :=
      Nat.div_pos hlo (Nat.two_pow_pos _)
    have hlt2 : (u - base + 1) / 2 ^ Nat.log 2 (u - base + 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; wr_omega
    wr_omega

/-- Exact `getD` specification of `ltBalStep` after `m ≤ leaves.length - 1` steps. -/
private lemma ltBalStep_getD {leaves : List ℕ} {base localCap : ℕ} {par0 left0 right0 : List ℕ}
    (hlen2 : 2 ≤ leaves.length) (hnd : leaves.Nodup)
    (hleaves_lt : ∀ x ∈ leaves, x < localCap)
    (hdisj : ∀ x ∈ leaves, ¬ (base ≤ x ∧ x < base + (leaves.length - 1)))
    (hcap : base + (leaves.length - 1) ≤ localCap)
    (hpL : par0.length = localCap) (hlL : left0.length = localCap) (hrL : right0.length = localCap) :
    let nInt := leaves.length - 1
    let nodeOf : ℕ → ℕ := fun idx => if idx < nInt then base + idx else leaves.getD (idx - nInt) 0
    ∀ m ≤ nInt,
      let st := ltBalStep leaves base leaves.length par0 left0 right0 m
      st.1.length = localCap ∧ st.2.1.length = localCap ∧ st.2.2.length = localCap ∧
      (∀ k < m, st.2.1.getD (base + k) localCap = nodeOf (2 * k + 1) ∧
        st.2.2.getD (base + k) localCap = nodeOf (2 * k + 2) ∧
        st.1.getD (nodeOf (2 * k + 1)) localCap = base + k ∧
        st.1.getD (nodeOf (2 * k + 2)) localCap = base + k) ∧
      (∀ u < localCap, (∀ k < m, u ≠ nodeOf (2 * k + 1) ∧ u ≠ nodeOf (2 * k + 2)) →
        st.1.getD u localCap = par0.getD u localCap) ∧
      (∀ u < localCap, (∀ k < m, u ≠ base + k) →
        st.2.1.getD u localCap = left0.getD u localCap ∧ st.2.2.getD u localCap = right0.getD u localCap) := by
  intro nInt nodeOf
  have hnode_lt : ∀ idx < 2 * leaves.length - 1, nodeOf idx < localCap := fun idx hidx => by
    dsimp only [nodeOf]
    split_ifs with h
    · wr_omega
    · rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hleaves_lt _ (List.getElem_mem _)
  have hnode_inj : ∀ i1 < 2 * leaves.length - 1, ∀ i2 < 2 * leaves.length - 1,
      nodeOf i1 = nodeOf i2 → i1 = i2 := fun i1 h1 i2 h2 heq => by
    dsimp only [nodeOf] at heq
    split_ifs at heq with hi1 hi2
    · wr_omega
    · rw [List.getD_eq_getElem _ _ (by wr_omega)] at heq
      exfalso; exact hdisj _ (List.getElem_mem (n := i2 - nInt) (by wr_omega)) (by wr_omega)
    · rw [List.getD_eq_getElem _ _ (by wr_omega)] at heq
      exfalso; exact hdisj _ (List.getElem_mem (n := i1 - nInt) (by wr_omega)) (by wr_omega)
    · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      wr_omega
  intro m; induction m with
  | zero =>
    intro _
    exact ⟨hpL, hlL, hrL, fun _ h => by wr_omega, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ m ih =>
    intro hm
    let st := ltBalStep leaves base leaves.length par0 left0 right0 m
    obtain ⟨hp, hl, hr, hdone, hpar_unt, hlr_unt⟩ := ih (by wr_omega)
    dsimp only [ltBalStep]
    let u := base + m
    let lN := nodeOf (2 * m + 1)
    let rN := nodeOf (2 * m + 2)
    have hu_lt : u < localCap := by dsimp only [u]; wr_omega
    have hlN_lt : lN < localCap := hnode_lt (2 * m + 1) (by wr_omega)
    have hrN_lt : rN < localCap := hnode_lt (2 * m + 2) (by wr_omega)
    have hlr_ne : lN ≠ rN := fun h => by have := hnode_inj (2 * m + 1) (by wr_omega) (2 * m + 2) (by wr_omega) h; wr_omega
    have hpar_len' : ((st.1.set lN u).set rN u).length = localCap := by
      rw [List.length_set, List.length_set]; exact hp
    have hleft_len' : (st.2.1.set u lN).length = localCap := by rw [List.length_set]; exact hl
    have hright_len' : (st.2.2.set u rN).length = localCap := by rw [List.length_set]; exact hr
    refine ⟨hpar_len', hleft_len', hright_len', ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkm : k = m
      · subst hkm
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hleft_len']; exact hu_lt), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by rw [hright_len']; exact hu_lt), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by rw [hpar_len']; exact hlN_lt),
            List.getElem_set_ne hlr_ne.symm, List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by rw [hpar_len']; exact hrN_lt), List.getElem_set_self]
      · have hk_lt : k < m := by wr_omega
        obtain ⟨h1, h2, h3, h4⟩ := hdone k hk_lt
        have hku_ne : base + k ≠ u := by dsimp only [u]; wr_omega
        have hl1_ne : nodeOf (2 * k + 1) ≠ lN := fun h => by
          have := hnode_inj (2 * k + 1) (by wr_omega) (2 * m + 1) (by wr_omega) h; wr_omega
        have hl2_ne : nodeOf (2 * k + 1) ≠ rN := fun h => by
          have := hnode_inj (2 * k + 1) (by wr_omega) (2 * m + 2) (by wr_omega) h; wr_omega
        have hr1_ne : nodeOf (2 * k + 2) ≠ lN := fun h => by
          have := hnode_inj (2 * k + 2) (by wr_omega) (2 * m + 1) (by wr_omega) h; wr_omega
        have hr2_ne : nodeOf (2 * k + 2) ≠ rN := fun h => by
          have := hnode_inj (2 * k + 2) (by wr_omega) (2 * m + 2) (by wr_omega) h; wr_omega
        have hnk1_lt : nodeOf (2 * k + 1) < localCap := hnode_lt _ (by wr_omega)
        have hnk2_lt : nodeOf (2 * k + 2) < localCap := hnode_lt _ (by wr_omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hleft_len']; wr_omega), List.getElem_set_ne hku_ne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hl]; wr_omega)]; exact h1
        · rw [List.getD_eq_getElem _ _ (by rw [hright_len']; wr_omega), List.getElem_set_ne hku_ne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hr]; wr_omega)]; exact h2
        · rw [List.getD_eq_getElem _ _ (by rw [hpar_len']; exact hnk1_lt),
            List.getElem_set_ne hl2_ne.symm, List.getElem_set_ne hl1_ne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hp]; exact hnk1_lt)]; exact h3
        · rw [List.getD_eq_getElem _ _ (by rw [hpar_len']; exact hnk2_lt),
            List.getElem_set_ne hr2_ne.symm, List.getElem_set_ne hr1_ne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hp]; exact hnk2_lt)]; exact h4
    · intro x hx hne
      have hne_m := hne m (Nat.lt_succ_self m)
      rw [List.getD_eq_getElem _ _ (by rw [hpar_len']; exact hx),
        List.getElem_set_ne hne_m.2.symm, List.getElem_set_ne hne_m.1.symm,
        ← List.getD_eq_getElem _ _ (by rw [hp]; exact hx)]
      exact hpar_unt x hx fun k hk => hne k (by wr_omega)
    · intro x hx hne
      have hne_m : x ≠ u := hne m (Nat.lt_succ_self m)
      constructor
      · rw [List.getD_eq_getElem _ _ (by rw [hleft_len']; exact hx),
          List.getElem_set_ne hne_m.symm, ← List.getD_eq_getElem _ _ (by rw [hl]; exact hx)]
        exact (hlr_unt x hx fun k hk => hne k (by wr_omega)).1
      · rw [List.getD_eq_getElem _ _ (by rw [hright_len']; exact hx),
          List.getElem_set_ne hne_m.symm, ← List.getD_eq_getElem _ _ (by rw [hr]; exact hx)]
        exact (hlr_unt x hx fun k hk => hne k (by wr_omega)).2

/-- Exact realization of `refGraftHeapLTree` by `refGraftLtBalRes`. -/
lemma refGraftLtBalRes_realizes {leaves : List ℕ} {base localCap : ℕ}
    {par0 left0 right0 : List ℕ}
    (hne : leaves ≠ []) (hnd : leaves.Nodup)
    (hleaves_lt : ∀ x ∈ leaves, x < localCap)
    (hdisj : ∀ x ∈ leaves, ¬ (base ≤ x ∧ x < base + (leaves.length - 1)))
    (hcap : base + (leaves.length - 1) ≤ localCap)
    (hpL : par0.length = localCap) (hlL : left0.length = localCap) (hrL : right0.length = localCap) :
    let res := refGraftLtBalRes leaves base localCap par0 left0 right0
    RefGraftLTreeFlat localCap res.2.1 res.2.2.1 res.2.2.2
      (refGraftHeapLTree leaves hne) res.1 localCap (Finset.Ico base (base + (leaves.length - 1))) ∧
    (∀ u < localCap, u ∉ leaves → ¬ (base ≤ u ∧ u < base + (leaves.length - 1)) →
      res.2.1.getD u localCap = par0.getD u localCap) ∧
    (∀ u < localCap, ¬ (base ≤ u ∧ u < base + (leaves.length - 1)) →
      res.2.2.1.getD u localCap = left0.getD u localCap ∧
      res.2.2.2.getD u localCap = right0.getD u localCap) := by
  have hlen_pos : 1 ≤ leaves.length := List.length_pos_of_ne_nil hne
  unfold refGraftLtBalRes
  by_cases hlt2 : leaves.length < 2
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt2 h]
    have hlen1 : leaves.length = 1 := by wr_omega
    have hr_lt : leaves.getD 0 0 < localCap := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hleaves_lt _ (List.getElem_mem _)
    have htree : refGraftHeapLTree leaves hne = LTree.leaf (leaves.getD 0 0) := by
      unfold refGraftHeapLTree; rw [refGraftHeapLTreeGo]
      have h0 : ¬ (0 < leaves.length - 1) := by wr_omega
      rw [dite_eq_right h0, List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [Nat.zero_sub]
    have hIco : Finset.Ico base (base + (leaves.length - 1)) = ∅ := by
      rw [hlen1]; simp
    refine ⟨?_, ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · rw [htree, hIco]
      refine ⟨rfl, hr_lt, rfl, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hr_lt), List.getElem_set_self]
    · intro u hu huL _
      have hne0 : u ≠ leaves.getD 0 0 := fun h =>
        huL (by rw [h, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hu),
        List.getElem_set_ne hne0.symm, ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hu)]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt2]
    have hlen2 : 2 ≤ leaves.length := by wr_omega
    let par1 := par0.set base localCap
    have hpL1 : par1.length = localCap := by simp [par1, hpL]
    have hstep := ltBalStep_getD hlen2 hnd hleaves_lt hdisj hcap hpL1 hlL hrL (leaves.length - 1) le_rfl
    obtain ⟨hpF, hlF, hrF, hdone, hpar_unt, hlr_unt⟩ := hstep
    let st := ltBalStep leaves base leaves.length par1 left0 right0 (leaves.length - 1)
    let nInt := leaves.length - 1
    let nodeOf : ℕ → ℕ := fun idx => if idx < nInt then base + idx else leaves.getD (idx - nInt) 0
    have hpar_base : st.1.getD base localCap = localCap := by
      have hnot_ch : ∀ k < nInt, base ≠ nodeOf (2 * k + 1) ∧ base ≠ nodeOf (2 * k + 2) := fun k hk => by
        dsimp only [nodeOf]
        constructor <;> split_ifs with h
        · wr_omega
        · rw [List.getD_eq_getElem _ _ (by wr_omega)]
          intro heq; exact hdisj _ (List.getElem_mem (n := 2 * k + 1 - nInt) (by wr_omega)) (by wr_omega)
        · wr_omega
        · rw [List.getD_eq_getElem _ _ (by wr_omega)]
          intro heq; exact hdisj _ (List.getElem_mem (n := 2 * k + 2 - nInt) (by wr_omega)) (by wr_omega)
      rw [hpar_unt base (by wr_omega) hnot_ch]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; wr_omega), List.getElem_set_self]
    have hnode_lt : ∀ idx < 2 * leaves.length - 1, nodeOf idx < localCap := fun idx hidx => by
      dsimp only [nodeOf]; split_ifs with h
      · wr_omega
      · rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hleaves_lt _ (List.getElem_mem _)
    have hnode_ne : ∀ i1 < 2 * leaves.length - 1, ∀ i2 < 2 * leaves.length - 1,
        i1 ≠ i2 → nodeOf i1 ≠ nodeOf i2 := fun i1 h1 i2 h2 hne' heq => by
      dsimp only [nodeOf] at heq
      split_ifs at heq with hi1 hi2
      · wr_omega
      · rw [List.getD_eq_getElem _ _ (by wr_omega)] at heq
        exact hdisj _ (List.getElem_mem (n := i2 - nInt) (by wr_omega)) (by wr_omega)
      · rw [List.getD_eq_getElem _ _ (by wr_omega)] at heq
        exact hdisj _ (List.getElem_mem (n := i1 - nInt) (by wr_omega)) (by wr_omega)
      · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at heq
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq; wr_omega
    -- Structural induction for refGraftHeapLTreeGo leaves i hi
    have hgo : ∀ (i : ℕ) (hi : i < 2 * leaves.length - 1),
        RefGraftLTreeFlat localCap st.1 st.2.1 st.2.2
          (refGraftHeapLTreeGo leaves i hi) (nodeOf i)
          (if i = 0 then localCap else base + (i - 1) / 2)
          (heapSubInts leaves.length base i) := by
      intro i
      induction d : 2 * leaves.length - 1 - i using Nat.strongRecOn generalizing i with
      | ind d ih =>
        intro hi
        rw [refGraftHeapLTreeGo, heapSubInts]
        by_cases hlt : i < leaves.length - 1
        · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          have hni_eq : nodeOf i = base + i := by dsimp only [nodeOf, nInt]; simp only [hlt, ↓reduceIte]
          obtain ⟨hL_i, hR_i, hPL_i, hPR_i⟩ := hdone i hlt
          have hpar_i : st.1.getD (base + i) localCap = if i = 0 then localCap else base + (i - 1) / 2 := by
            by_cases hi0 : i = 0
            · subst hi0; simp only [Nat.add_zero, ↓reduceIte]; exact hpar_base
            · simp only [hi0, ↓reduceIte]
              wr_set p := (i - 1) / 2
              have hp_lt : p < nInt := by wr_omega
              obtain ⟨_, _, hpL, hpR⟩ := hdone p hp_lt
              by_cases hodd : i % 2 = 1
              · have h1 : 2 * p + 1 = i := by wr_omega
                rw [h1] at hpL; rw [← hni_eq]; exact hpL
              · have h2 : 2 * p + 2 = i := by wr_omega
                rw [h2] at hpR; rw [← hni_eq]; exact hpR
          have hnotL : base + i ∉ heapSubInts leaves.length base (2 * i + 1) := fun hm => by
            have := Finset.mem_Ico.mp (heapSubInts_subset_Ico leaves.length base (2 * i + 1) hm); wr_omega
          have hnotR : base + i ∉ heapSubInts leaves.length base (2 * i + 2) := fun hm => by
            have := Finset.mem_Ico.mp (heapSubInts_subset_Ico leaves.length base (2 * i + 2) hm); wr_omega
          have hsubL := ih _ (by wr_omega) (2 * i + 1) rfl (by wr_omega)
          have hsubR := ih _ (by wr_omega) (2 * i + 2) rfl (by wr_omega)
          have hdiv1 : (if 2 * i + 1 = 0 then localCap else base + (2 * i + 1 - 1) / 2) = base + i := by
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; congr 1; wr_omega
          have hdiv2 : (if 2 * i + 2 = 0 then localCap else base + (2 * i + 2 - 1) / 2) = base + i := by
            simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]; congr 1; wr_omega
          rw [hdiv1] at hsubL; rw [hdiv2] at hsubR
          rw [hni_eq]
          exact ⟨nodeOf (2 * i + 1), nodeOf (2 * i + 2),
            heapSubInts leaves.length base (2 * i + 1), heapSubInts leaves.length base (2 * i + 2),
            by wr_omega, hpar_i, hL_i, hR_i, hnode_ne _ (by wr_omega) _ (by wr_omega) (by wr_omega),
            hnotL, hnotR, heapSubInts_disjoint_children leaves.length base i, rfl, hsubL, hsubR⟩
        · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          have hi0 : i ≠ 0 := by wr_omega
          simp only [hi0, ↓reduceIte]
          have hni_eq : nodeOf i = leaves[i - nInt]'(by wr_omega) := by
            dsimp only [nodeOf, nInt]; rw [ite_eq_right_iff.mpr fun h => absurd h hlt, List.getD_eq_getElem _ _ (by wr_omega)]
          wr_set p := (i - 1) / 2
          have hp_lt : p < nInt := by wr_omega
          obtain ⟨_, _, hpL, hpR⟩ := hdone p hp_lt
          have hpar_i : st.1.getD (leaves[i - nInt]'(by wr_omega)) localCap = base + p := by
            by_cases hodd : i % 2 = 1
            · have h1 : 2 * p + 1 = i := by wr_omega
              rw [h1] at hpL; rw [← hni_eq]; exact hpL
            · have h2 : 2 * p + 2 = i := by wr_omega
              rw [h2] at hpR; rw [← hni_eq]; exact hpR
          exact ⟨hni_eq, hleaves_lt _ (List.getElem_mem _), rfl, hpar_i⟩
    have htop := hgo 0 (by wr_omega)
    have hn0 : nodeOf 0 = base := by
      dsimp only [nodeOf]
      have h0n : 0 < nInt := by wr_omega
      simp only [h0n, ↓reduceIte, Nat.add_zero]
    rw [hn0, heapSubInts_zero] at htop
    simp only [↓reduceIte] at htop
    refine ⟨htop, ?_, ?_⟩
    · intro u hu huL huB
      have hnot_ch : ∀ k < nInt, u ≠ nodeOf (2 * k + 1) ∧ u ≠ nodeOf (2 * k + 2) := fun k hk => by
        dsimp only [nodeOf]
        constructor <;> split_ifs with h
        · intro heq; exact huB ⟨by wr_omega, by wr_omega⟩
        · rw [List.getD_eq_getElem _ _ (by wr_omega)]; intro heq; exact huL (heq ▸ List.getElem_mem _)
        · intro heq; exact huB ⟨by wr_omega, by wr_omega⟩
        · rw [List.getD_eq_getElem _ _ (by wr_omega)]; intro heq; exact huL (heq ▸ List.getElem_mem _)
      rw [hpar_unt u hu hnot_ch]
      have hne_b : u ≠ base := fun h => huB ⟨by wr_omega, by wr_omega⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hu),
        List.getElem_set_ne hne_b.symm, ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hu)]
    · intro u hu huB
      exact hlr_unt u hu fun k hk heq => huB ⟨by wr_omega, by wr_omega⟩

end RefGraftHeapBridge

end MinorDecomp.Dyn
