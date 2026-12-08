module

public import MinorDecomp.Dyn.ShallowTD
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Tactic
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Deterministic Word-RAM Shallow Binary Tree Decompositions (`[BH98, Lemma 2.2]`)

This file implements and verifies the linear-time `O((k' + 1) · |V(T)|)` deterministic Word-RAM
algorithm for **Lemma 2.2** of Bodlaender–Hagerup (`[BH98]`, *SIAM J. Comput.* 1998) via iterative
**2-portal rake-and-compress** on binary rooted tree decompositions:

* **Section 1 (Pure 2-portal rake-and-compress & correctness):**
  - `RCCluster`: each active node `c` of the contracted binary tree `T_r` carries a built binary
    bag tree `bt : BTree`, a covered subset of original tree nodes `cov : Finset (Fin m)`, an
    optional parent portal `pTop : Option (Fin m)`, and an optional bottom portal `pBot : Option (Fin m)`,
    maintaining `bt.rootBag = bagOpt pTop ∪ bagOpt pBot` (`≤ 2` original bags).
  - **One round (`rcRound`):**
    1. **Rake:** each active node `p` with an active leaf child rakes one leaf child `v`
       (creating 1 binary node with bag `bagOpt pTop[p] ∪ bagOpt pBot[p]`, plus a unary forget
       node if `p` becomes a leaf).
    2. **Compress:** greedily match disjoint edges `(u, v)` where `u` has 1 active child `v`,
       neither `u` nor `v` was touched by Rake (so `v` is non-leaf), merging `u` and `v` via
       1 binary node (`bagOpt pTop[u] ∪ bagOpt pBot[u] ∪ bagOpt pBot[v]`, `≤ 3` original bags,
       width `≤ 3k' + 2`) and 1 unary forget node (`bagOpt pTop[u] ∪ bagOpt pBot[v]`, `≤ 2` bags).
  - **Constant-fraction shrinkage (`rc_six_mul_elim_ge`):** in every round with `m ≥ 2` active
    nodes, `6 * (R + C) ≥ m + 1`, so active nodes drop by a factor `≤ 5/6`, giving `O(log m)`
    rounds, output height `O(log m)`, output size `≤ 3m`, width `≤ 3k' + 2`, and geometric
    total work `∑ m_r ≤ 6m` → **true linear time `O((k' + 1) · m)`**.
* **Section 2 (Verified deterministic Word-RAM implementation `shallowTDMod`):**
  - Sorted-bag union (`tdSortedUnion2`, `tdSortedUnion3`) in `O(B + 1)`.
  - One rake-and-compress round (`rcMarkRake`, `rcMarkCompress`, `rcApplyRound`) in `O(alive · B + 1)`.
  - Full iterative driver `rcBuildShallow` in `O(m · (k' + 1) + 1)` using `O(m · (k' + 1))` words.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Pure 2-Portal Rake-and-Compress Mathematics -/

section RakeCompressMath

/-- Union of `0`, `1`, or `2` original bags specified by optional portals. -/
def optBag {V : Type*} (bag : V → Finset ℕ) : Option V → Finset ℕ
  | none => ∅
  | some u => bag u

/-- Binary tree leaf-count identity on a finite rooted binary tree `T` with `|V| ≥ 2`:
`#(2-child nodes) + 1 = #(leaves)`, so `#(1-child nodes) + 2 * #(leaves) = |V| + 1`. -/
lemma binary_tree_degree_identity {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (hbin : T.IsBinary) (hm : 2 ≤ Fintype.card V) :
    let leaves := Finset.univ.filter fun u : V => (T.children u).card = 0
    let deg1 := Finset.univ.filter fun u : V => (T.children u).card = 1
    let deg2 := Finset.univ.filter fun u : V => (T.children u).card = 2
    deg2.card + 1 = leaves.card ∧ deg1.card + 2 * leaves.card = Fintype.card V + 1 := by
  intro leaves deg1 deg2
  -- Sum of `|(T.children u)|` over all `u` equals `|V| - 1` (every non-root has a unique parent).
  have hsum_children : ∑ u : V, (T.children u).card = Fintype.card V - 1 := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V) (fun u => T.children u) := by
      intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwu hwv
      have h1 := (T.mem_children_iff).mp hwu
      have h2 := (T.mem_children_iff).mp hwv
      rw [h1] at h2
      exact huv (Option.some.inj h2)
    have hbi : (Finset.univ : Finset V).biUnion (fun u => T.children u) =
        Finset.univ.erase T.root := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RootedTree.mem_children_iff,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨u, hu⟩ hwr
        rw [hwr, T.parent_root] at hu
        cases hu
      · intro hne
        cases hp : T.parent w with
        | none => exact absurd (T.parent_eq_none_iff.mp hp) hne
        | some p => exact ⟨p, rfl⟩
    rw [← Finset.card_biUnion (by simpa using hdisj), hbi, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  -- Partition `Finset.univ` into `leaves`, `deg1`, `deg2`.
  have hpart_disj12 : Disjoint leaves deg1 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [leaves, deg1, Finset.mem_filter] at hu1 hu2; wr_omega
  have hpart_disj12_3 : Disjoint (leaves ∪ deg1) deg2 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [leaves, deg1, deg2, Finset.mem_union, Finset.mem_filter] at hu1 hu2; wr_omega
  have hpart_un : (leaves ∪ deg1) ∪ deg2 = Finset.univ := by
    ext u; simp only [leaves, deg1, deg2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have := hbin u; wr_omega
  have hcard_sum : leaves.card + deg1.card + deg2.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hpart_disj12,
      ← Finset.card_union_of_disjoint hpart_disj12_3, hpart_un, Finset.card_univ]
  have hsum_split : ∑ u : V, (T.children u).card = deg1.card + 2 * deg2.card := by
    rw [← hpart_un, Finset.sum_union hpart_disj12_3, Finset.sum_union hpart_disj12]
    have s0 : ∑ u ∈ leaves, (T.children u).card = 0 :=
      Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp hu).2
    have s1 : ∑ u ∈ deg1, (T.children u).card = deg1.card := by
      calc ∑ u ∈ deg1, (T.children u).card = ∑ _u ∈ deg1, 1 :=
            Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        _ = deg1.card := by simp
    have s2 : ∑ u ∈ deg2, (T.children u).card = 2 * deg2.card := by
      calc ∑ u ∈ deg2, (T.children u).card = ∑ _u ∈ deg2, 2 :=
            Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        _ = 2 * deg2.card := by simp [Nat.mul_comm]
    wr_omega
  wr_omega

/-- Constant-fraction elimination lemma for one rake-and-compress round on a finite binary rooted
tree `T` with `m ≥ 2` nodes:
- `R` = number of nodes that have at least one leaf child (each rakes 1 leaf child);
- `C` = size of any maximal matching among directed edges `(u, v)` where `u` has unique child `v`
  and neither `u` nor `v` has a leaf child.
Then `6 * (R + C) ≥ m + 1`, so `m - (R + C) ≤ 5 * m / 6`! -/
theorem rc_six_mul_elim_ge {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (hbin : T.IsBinary) (hm : 2 ≤ Fintype.card V)
    (rakeParents : Finset V)
    (hrake : ∀ p : V, p ∈ rakeParents ↔ ∃ c ∈ T.children p, (T.children c).card = 0)
    (compPairs : Finset (V × V))
    (hcomp_valid : ∀ e ∈ compPairs,
      T.children e.1 = {e.2} ∧ e.1 ∉ rakeParents ∧ e.2 ∉ rakeParents)
    (hcomp_max : ∀ u v : V,
      T.children u = {v} → u ∉ rakeParents → v ∉ rakeParents →
      ∃ e ∈ compPairs, e.1 = u ∨ e.2 = u ∨ e.1 = v ∨ e.2 = v) :
    6 * (rakeParents.card + compPairs.card) ≥ Fintype.card V + 1 := by
  have hdeg := binary_tree_degree_identity T hbin hm
  wr_set leaves := Finset.univ.filter fun u : V => (T.children u).card = 0
  wr_set deg1 := Finset.univ.filter fun u : V => (T.children u).card = 1
  -- Step 1: `2 * rakeParents.card ≥ leaves.card`.
  have hrake_ge : leaves.card ≤ 2 * rakeParents.card := by
    have hsub : leaves ⊆ rakeParents.biUnion (fun p => T.children p) := by
      intro c hc
      have hc0 : (T.children c).card = 0 := (Finset.mem_filter.mp hc).2
      have hne : c ≠ T.root := by
        intro hr; subst hr
        have : Fintype.card V ≤ 1 := by
          by_contra hgt
          have hne_other : ∃ x : V, x ≠ T.root := by
            by_contra hall; push Not at hall
            have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
              rw [hall a, hall b]
            wr_omega
          obtain ⟨x, hx⟩ := hne_other
          -- Climb from `x` to root; the last step before root is a child of root!
          obtain ⟨d, hd⟩ := T.reaches_root x
          have hpos : 0 < d := by
            cases d with
            | zero =>
              dsimp only [Function.iterate_zero, id_eq] at hd
              exact absurd (Option.some.inj hd) hx
            | succ _ => exact Nat.succ_pos _
          have hno : ∀ k, ∀ z : V, (parentStep T.parent)^[k + 1] (some z) ≠ some T.root := by
            intro k
            induction k with
            | zero =>
              intro z hz
              dsimp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, parentStep] at hz
              have hch : z ∈ T.children T.root := (T.mem_children_iff).mpr hz
              have hempty : T.children T.root = ∅ := Finset.card_eq_zero.mp hc0
              rw [hempty] at hch; exact Finset.notMem_empty z hch
            | succ k ih =>
              intro z hz
              rw [Function.iterate_succ_apply] at hz
              cases hp : T.parent z with
              | none =>
                have : (parentStep T.parent)^[k + 1] none = none := by
                  clear hz
                  induction (k + 1) with
                  | zero => rfl
                  | succ j ihj => rw [Function.iterate_succ_apply, parentStep]; exact ihj
                change (parentStep T.parent)^[k + 1] (T.parent z) = some T.root at hz
                rw [hp, this] at hz; cases hz
              | some p =>
                change (parentStep T.parent)^[k + 1] (T.parent z) = some T.root at hz
                rw [hp] at hz; exact ih p hz
          cases d with
          | zero => wr_omega
          | succ k => exact hno k x hd
        wr_omega
      cases hp : T.parent c with
      | none => exact absurd (T.parent_eq_none_iff.mp hp) hne
      | some p =>
        have hcp : c ∈ T.children p := (T.mem_children_iff).mpr hp
        exact Finset.mem_biUnion.mpr ⟨p, (hrake p).mpr ⟨c, hcp, hc0⟩, hcp⟩
    calc leaves.card ≤ (rakeParents.biUnion (fun p => T.children p)).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ rakeParents, (T.children p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ rakeParents, 2 := Finset.sum_le_sum fun p _ => hbin p
      _ = 2 * rakeParents.card := by simp [Nat.mul_comm]
  -- Step 2: Count free `deg1` nodes `freeDeg1 := deg1.filter (fun u => u ∉ rakeParents ∧ child(u) ∉ rakeParents)`.
  -- Each `u ∈ deg1 \ freeDeg1` either is in `rakeParents` or has its unique child in `rakeParents`
  -- (injective because each node has at most one parent!).
  wr_set freeDeg1 := deg1.filter fun u => u ∉ rakeParents ∧ ∀ v ∈ T.children u, v ∉ rakeParents
  have hfree_ge : deg1.card ≤ freeDeg1.card + 2 * rakeParents.card := by
    wr_set bad1 := deg1.filter fun u => u ∈ rakeParents
    wr_set bad2 := deg1.filter fun u => ∃ v ∈ T.children u, v ∈ rakeParents
    have hcov : deg1 ⊆ freeDeg1 ∪ (bad1 ∪ bad2) := by
      intro u hu
      by_cases h1 : u ∈ rakeParents
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩))
      · by_cases h2 : ∃ v ∈ T.children u, v ∈ rakeParents
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h2⟩))
        · push Not at h2
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1, h2⟩)
    have hb1 : bad1.card ≤ rakeParents.card :=
      Finset.card_le_card fun u hu => (Finset.mem_filter.mp hu).2
    have hb2 : bad2.card ≤ rakeParents.card := by
      -- Map each `u ∈ bad2` to a witness `v ∈ T.children u ∩ rakeParents`; `T.parent v = some u` gives injectivity!
      have hex : ∀ u ∈ bad2, ∃ v ∈ rakeParents, v ∈ T.children u := fun u hu => by
        obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp hu).2; exact ⟨v, hv2, hv1⟩
      choose f hf_mem hf_ch using hex
      refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ bad2 then f u h else T.root)
        (fun u hu => by
          have hu' : u ∈ bad2 := hu
          simp only [hu', ↓reduceDIte]; exact hf_mem u hu') ?_
      intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ bad2 := hu₁
      have hu₂' : u₂ ∈ bad2 := hu₂
      simp only [hu₁', hu₂', ↓reduceDIte] at heq
      have hp1 := (T.mem_children_iff).mp (hf_ch u₁ hu₁')
      have hp2 := (T.mem_children_iff).mp (hf_ch u₂ hu₂')
      rw [heq] at hp1
      rw [hp1] at hp2
      exact Option.some.inj hp2
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le freeDeg1 (bad1 ∪ bad2)
    have h3 := Finset.card_union_le bad1 bad2
    wr_omega
  have hcomp_cov : freeDeg1.card ≤ 3 * compPairs.card := by
    let coverOf (e : V × V) : Finset V :=
      ({e.1, e.2} : Finset V) ∪ match T.parent e.1 with | none => ∅ | some p => {p}
    have hcard_cov : ∀ e : V × V, (coverOf e).card ≤ 3 := fun e => by
      dsimp only [coverOf]
      refine le_trans (Finset.card_union_le _ _) ?_
      have h12 : ({e.1, e.2} : Finset V).card ≤ 2 := Finset.card_le_two
      cases T.parent e.1 <;> simp <;> wr_omega
    have hsub : freeDeg1 ⊆ compPairs.biUnion coverOf := by
      intro u hu
      obtain ⟨hu1, hunr, hcnr⟩ := Finset.mem_filter.mp hu
      have hcard1 : (T.children u).card = 1 := (Finset.mem_filter.mp hu1).2
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
      have hvnr : v ∉ rakeParents := hcnr v (hv_eq ▸ Finset.mem_singleton_self v)
      obtain ⟨e, he_mem, hcase⟩ := hcomp_max u v hv_eq hunr hvnr
      refine Finset.mem_biUnion.mpr ⟨e, he_mem, ?_⟩
      dsimp only [coverOf]
      rcases hcase with rfl | rfl | h1 | h2
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
      · have hpe : T.parent e.1 = some u := by
          rw [h1]; exact (T.mem_children_iff).mp (hv_eq ▸ Finset.mem_singleton_self v)
        rw [hpe]; exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
      · -- `e.2 = v` and `T.children e.1 = {e.2}` and `T.children u = {v}` implies `u = e.1`!
        have hp1 : T.parent v = some u := (T.mem_children_iff).mp (hv_eq ▸ Finset.mem_singleton_self v)
        have hp2 : T.parent v = some e.1 := by
          rw [← h2]; exact (T.mem_children_iff).mp ((hcomp_valid e he_mem).1 ▸ Finset.mem_singleton_self e.2)
        rw [hp1] at hp2
        have hue : u = e.1 := Option.some.inj hp2
        rw [hue]; exact Finset.mem_union_left _ (by simp)
    calc freeDeg1.card ≤ (compPairs.biUnion coverOf).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ compPairs, (coverOf e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ compPairs, 3 := Finset.sum_le_sum fun e _ => hcard_cov e
      _ = 3 * compPairs.card := by simp [Nat.mul_comm]
  wr_omega

/-- Pure sorted deduplicated union of two strictly increasing `List ℕ`s. -/
def sortedUnion : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs =>
      if a < b then a :: sortedUnion as (b :: bs)
      else if b < a then b :: sortedUnion (a :: as) bs
      else a :: sortedUnion as bs

lemma sortedUnion_nil_left (bs : List ℕ) : sortedUnion [] bs = bs := by cases bs <;> simp [sortedUnion]
lemma sortedUnion_nil_right (as : List ℕ) : sortedUnion as [] = as := by cases as <;> simp [sortedUnion]

lemma mem_sortedUnion_iff : ∀ (as bs : List ℕ) (x : ℕ),
    as.Pairwise (· < ·) → bs.Pairwise (· < ·) →
    (x ∈ sortedUnion as bs ↔ x ∈ as ∨ x ∈ bs)
  | [], bs, x, _, _ => by simp [sortedUnion_nil_left]
  | a :: as, [], x, _, _ => by simp [sortedUnion_nil_right]
  | a :: as, b :: bs, x, ha, hb => by
      have ha' := (List.pairwise_cons.mp ha).2
      have hb' := (List.pairwise_cons.mp hb).2
      simp only [sortedUnion]
      split_ifs with h1 h2
      · rw [List.mem_cons, mem_sortedUnion_iff as (b :: bs) x ha' hb]; simp [List.mem_cons]; tauto
      · rw [List.mem_cons, mem_sortedUnion_iff (a :: as) bs x ha hb']; simp [List.mem_cons]; tauto
      · have hab : a = b := by wr_omega
        subst hab
        rw [List.mem_cons, mem_sortedUnion_iff as bs x ha' hb']; simp [List.mem_cons]; tauto

lemma sortedUnion_pairwise_lt : ∀ (as bs : List ℕ),
    as.Pairwise (· < ·) → bs.Pairwise (· < ·) → (sortedUnion as bs).Pairwise (· < ·)
  | [], bs, _, hb => by simpa [sortedUnion_nil_left] using hb
  | a :: as, [], ha, _ => by simpa [sortedUnion_nil_right] using ha
  | a :: as, b :: bs, ha, hb => by
      obtain ⟨ha1, ha2⟩ := List.pairwise_cons.mp ha
      obtain ⟨hb1, hb2⟩ := List.pairwise_cons.mp hb
      simp only [sortedUnion]
      split_ifs with h1 h2
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, sortedUnion_pairwise_lt as (b :: bs) ha2 hb⟩
        rcases (mem_sortedUnion_iff as (b :: bs) y ha2 hb).mp hy with hya | hyb
        · exact ha1 y hya
        · rcases List.mem_cons.mp hyb with rfl | hyb'
          · exact h1
          · exact lt_trans h1 (hb1 y hyb')
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, sortedUnion_pairwise_lt (a :: as) bs ha hb2⟩
        rcases (mem_sortedUnion_iff (a :: as) bs y ha hb2).mp hy with hya | hyb
        · rcases List.mem_cons.mp hya with rfl | hya'
          · exact h2
          · exact lt_trans h2 (ha1 y hya')
        · exact hb1 y hyb
      · have hab : a = b := by wr_omega
        subst hab
        rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, sortedUnion_pairwise_lt as bs ha2 hb2⟩
        rcases (mem_sortedUnion_iff as bs y ha2 hb2).mp hy with hya | hyb
        · exact ha1 y hya
        · exact hb1 y hyb

lemma sortedUnion_length_le : ∀ (as bs : List ℕ), (sortedUnion as bs).length ≤ as.length + bs.length
  | [], bs => by simp [sortedUnion_nil_left]
  | a :: as, [] => by simp [sortedUnion_nil_right]
  | a :: as, b :: bs => by
      simp only [sortedUnion]
      split_ifs
      · have := sortedUnion_length_le as (b :: bs); simp at this ⊢; wr_omega
      · have := sortedUnion_length_le (a :: as) bs; simp at this ⊢; wr_omega
      · have := sortedUnion_length_le as bs; simp at this ⊢; wr_omega

lemma sortedUnion_eq_finset_union (A B : Finset ℕ) :
    sortedUnion (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) = (A ∪ B).sort (· ≤ ·) := by
  have to_lt : ∀ S : Finset ℕ, (S.sort (· ≤ ·)).Pairwise (· < ·) := fun S => by
    have hnd := S.sort_nodup (· ≤ ·)
    have hle := S.pairwise_sort (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have h1 := sortedUnion_pairwise_lt _ _ (to_lt A) (to_lt B)
  have h2 := to_lt (A ∪ B)
  -- Two strictly increasing lists with identical elements are equal!
  suffices h : ∀ l₁ l₂ : List ℕ, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ by
    refine h _ _ h1 h2 fun x => ?_
    rw [mem_sortedUnion_iff _ _ _ (to_lt A) (to_lt B), Finset.mem_sort, Finset.mem_sort,
      Finset.mem_sort, Finset.mem_union]
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b bs => have h := (hmem b).mpr (List.mem_cons_self ..); simp at h
  | cons a as ih =>
    intro l₂ hp1 hp2 hmem
    cases l₂ with
    | nil => have h := (hmem a).mp (List.mem_cons_self ..); simp at h
    | cons b bs =>
      obtain ⟨ha1, ha2⟩ := List.pairwise_cons.mp hp1
      obtain ⟨hb1, hb2⟩ := List.pairwise_cons.mp hp2
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · exact absurd (lt_trans (hb1 a ha_bs) (ha1 b hb_as)) (lt_irrefl _)
      subst hab
      congr 1
      refine ih bs ha2 hb2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd (ha1 x hxa) (lt_irrefl _)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd (hb1 x hxb) (lt_irrefl _)
        · exact hxa

end RakeCompressMath

/-! ## Section 2: Verified Word-RAM Sorted Bag Union (`tdSortedUnion2`, `tdSortedUnion3`) -/

section WramSortedUnion

/-- Merges two strictly increasing sorted arrays `pa[0..la)` and `pb[0..lb)` into `pOut`,
deduplicating equal elements and returning the output length (`O(la + lb + 1)`). -/
wram_def tdSortedUnion2 (pa, la, pb, lb, pOut) {
  i := 0
  j := 0
  k := 0
  while (i < la) * (j < lb) {
    va := mem[pa + i]
    vb := mem[pb + j]
    if va < vb {
      mem[pOut + k] := va
      i := i + 1
      k := k + 1
    } else {
      if vb < va {
        mem[pOut + k] := vb
        j := j + 1
        k := k + 1
      } else {
        mem[pOut + k] := va
        i := i + 1
        j := j + 1
        k := k + 1
      }
    }
  }
  while i < la {
    va := mem[pa + i]
    mem[pOut + k] := va
    i := i + 1
    k := k + 1
  }
  while j < lb {
    vb := mem[pb + j]
    mem[pOut + k] := vb
    j := j + 1
    k := k + 1
  }
  return k
}

/-- Specification for `tdSortedUnion2`. -/
def tdSortedUnion2Spec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (as, bs, cap) args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pOut : ℕ),
      ⌜args = [pa, as.length, pb, bs.length, pOut] ∧
        as.Pairwise (· < ·) ∧ bs.Pairwise (· < ·) ∧
        as.length + bs.length ≤ cap ∧
        cap + 16 < 2 ^ ws⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.block pOut cap
  post := fun (as, bs, cap) args k =>
    ⨆ (pa : ℕ) (pb : ℕ) (pOut : ℕ),
      let u := sortedUnion as bs
      ⌜args = [pa, as.length, pb, bs.length, pOut] ∧ k = u.length⌝ *
      Assn.list pa as * Assn.list pb bs *
      Assn.list pOut u * Assn.block (pOut + u.length) (cap - u.length)

private lemma sortedUnion_step_lt {as bs : List ℕ} {i j : ℕ}
    (hi : i < as.length) (hj : j < bs.length) (hlt : as[i]'hi < bs[j]'hj) :
    sortedUnion (as.drop i) (bs.drop j) = as[i]'hi :: sortedUnion (as.drop (i + 1)) (bs.drop j) := by
  conv_lhs => rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
  simp only [sortedUnion, hlt, ↓reduceIte]
  rw [← List.drop_eq_getElem_cons hj]

private lemma sortedUnion_step_gt {as bs : List ℕ} {i j : ℕ}
    (hi : i < as.length) (hj : j < bs.length) (hgt : bs[j]'hj < as[i]'hi) :
    sortedUnion (as.drop i) (bs.drop j) = bs[j]'hj :: sortedUnion (as.drop i) (bs.drop (j + 1)) := by
  have hnlt : ¬ as[i]'hi < bs[j]'hj := by wr_omega
  conv_lhs => rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
  simp only [sortedUnion, hnlt, hgt, ↓reduceIte]
  rw [← List.drop_eq_getElem_cons hi]

private lemma sortedUnion_step_eq {as bs : List ℕ} {i j : ℕ}
    (hi : i < as.length) (hj : j < bs.length) (heq : as[i]'hi = bs[j]'hj) :
    sortedUnion (as.drop i) (bs.drop j) = as[i]'hi :: sortedUnion (as.drop (i + 1)) (bs.drop (j + 1)) := by
  have h1 : ¬ as[i]'hi < bs[j]'hj := by wr_omega
  have h2 : ¬ bs[j]'hj < as[i]'hi := by wr_omega
  conv_lhs => rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
  simp only [sortedUnion, h1, h2, ↓reduceIte]

private irreducible_def TdSortedUnionInv (as bs : List ℕ) (i j : ℕ) (acc : List ℕ) : Prop :=
  i ≤ as.length ∧ j ≤ bs.length ∧
  acc.length ≤ i + j ∧
  acc ++ sortedUnion (as.drop i) (bs.drop j) = sortedUnion as bs

private irreducible_def TdSortedUnionTailBInv (as bs : List ℕ) (j : ℕ) (acc : List ℕ) : Prop :=
  j ≤ bs.length ∧
  acc.length + (bs.length - j) ≤ as.length + bs.length ∧
  acc ++ bs.drop j = sortedUnion as bs

private lemma block_pop_one_cell {p k cap : ℕ} (hlt : k < cap) :
    Assn.block (p + k) (cap - k) = Assn.block (p + k) 1 * Assn.block (p + (k + 1)) (cap - (k + 1)) := by
  have h1 : cap - k = 1 + (cap - (k + 1)) := by wr_omega
  have h2 : p + k + 1 = p + (k + 1) := by wr_omega
  rw [h1, Assn.block_add, h2]

private lemma block_one_eq_iSup_ptsto (p : ℕ) :
    Assn.block p 1 = ⨆ v0 : ℕ, (p ↦ v0) := by
  ext m c
  simp only [Assn.block, Assn.iSup_apply, Assn.pure_mul_apply]
  constructor
  · rintro ⟨l, hl, h⟩
    cases l with
    | nil => simp at hl
    | cons v rest =>
      cases rest with
      | nil => exact ⟨v, by simpa [Assn.list_cons, Assn.list_nil] using h⟩
      | cons _ _ => simp at hl
  · rintro ⟨v, h⟩
    exact ⟨[v], rfl, by simpa [Assn.list_cons, Assn.list_nil] using h⟩

theorem tdSortedUnion2_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdSortedUnion2) :
    Meets ws prog f ((tdSortedUnion2Spec ws).withCost fun (as, bs, _) _ =>
      90 * (as.length + bs.length) + 80) := by
  sep_enter ⟨as, bs, cap⟩ with hpa hpb hcap hws
  sep_apply (show Assn.block pOut cap = ⨆ initOut : List ℕ, ⌜initOut.length = cap⌝ * Assn.list pOut initOut from rfl)
  sep_words
  have hpOut_end : 0 < cap → pOut + cap ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pOut) h)
  sep_apply (show Assn.block pOut cap = Assn.list pOut [] * Assn.block (pOut + ([] : List ℕ).length) (cap - ([] : List ℕ).length) from by simp)
  sep_step -- i := 0
  sep_step -- j := 0
  sep_step -- k := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pa, as.length, pb, bs.length, pOut, st.1, st.2.1, st.2.2.1.length, st.2.2.2.1, st.2.2.2.2],
      TdSortedUnionInv as bs st.1 st.2.1 st.2.2.1,
      90 * ((as.length - st.1) + (bs.length - st.2.1)) + 50,
      [Assn.list pa as, Assn.list pb bs,
       Assn.list pOut st.2.2.1, Assn.block (pOut + st.2.2.1.length) (cap - st.2.2.1.length)]⟩ : SInv))
    (fun st => (as.length - st.1) + (bs.length - st.2.1))
    from (0, 0, [], 0, 0)
    with ⟨i, j, acc, va0, vb0⟩
  · -- Loop 1 body: `i < as.length ∧ j < bs.length`
    rw [TdSortedUnionInv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, hacc_le, hacc_eq⟩
    have hi_lt : i < as.length := by
      by_contra hge; simp [show ¬ i < as.length from hge] at hcond
    have hj_lt : j < bs.length := by
      by_contra hge; simp [show ¬ j < bs.length from hge] at hcond
    have hacc_lt_cap : acc.length < cap := by
      have hlen : (sortedUnion as bs).length ≤ as.length + bs.length := sortedUnion_length_le as bs
      have hne : 0 < (sortedUnion (as.drop i) (bs.drop j)).length := by
        rw [List.drop_eq_getElem_cons hi_lt, List.drop_eq_getElem_cons hj_lt]
        simp only [sortedUnion]; split_ifs <;> simp
      have hsum : acc.length + (sortedUnion (as.drop i) (bs.drop j)).length = (sortedUnion as bs).length := by
        rw [← List.length_append, hacc_eq]
      wr_omega
    have hpai_ws : pa + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpbj_ws : pb + j < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpoutk_ws : pOut + acc.length < 2 ^ ws := by have := hpOut_end (by wr_omega); wr_omega
    sep_step -- va := mem[pa + i]
    sep_step -- vb := mem[pb + j]
    sep_apply (block_pop_one_cell hacc_lt_cap)
    sep_apply (block_one_eq_iSup_ptsto (pOut + acc.length))
    sep_step -- if va < vb
    · sep_step -- mem[pOut + k] := va
      sep_step -- i := i + 1
      sep_apply (show Assn.list pOut acc * (pOut + acc.length ↦ as[i]'hi_lt) =
        Assn.list pOut (acc ++ [as[i]'hi_lt]) from by rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
      sep_apply (show Assn.block (pOut + (acc.length + 1)) (cap - (acc.length + 1)) =
        Assn.block (pOut + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by simp)
      have hinv' : TdSortedUnionInv as bs (i + 1) j (acc ++ [as[i]'hi_lt]) := by
        rw [TdSortedUnionInv_def]
        refine ⟨by wr_omega, hj_le, by simp; wr_omega, ?_⟩
        rw [List.append_assoc, List.singleton_append, ← sortedUnion_step_lt hi_lt hj_lt hcond_1, hacc_eq]
      sep_step -- k := k + 1 (back-edge)
    · sep_step -- if vb < va
      · sep_step -- mem[pOut + k] := vb
        sep_step -- j := j + 1
        sep_apply (show Assn.list pOut acc * (pOut + acc.length ↦ bs[j]'hj_lt) =
          Assn.list pOut (acc ++ [bs[j]'hj_lt]) from by rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
        sep_apply (show Assn.block (pOut + (acc.length + 1)) (cap - (acc.length + 1)) =
          Assn.block (pOut + (acc ++ [bs[j]'hj_lt]).length) (cap - (acc ++ [bs[j]'hj_lt]).length) from by simp)
        have hinv' : TdSortedUnionInv as bs i (j + 1) (acc ++ [bs[j]'hj_lt]) := by
          rw [TdSortedUnionInv_def]
          refine ⟨hi_le, by wr_omega, by simp; wr_omega, ?_⟩
          rw [List.append_assoc, List.singleton_append, ← sortedUnion_step_gt hi_lt hj_lt hcond_2, hacc_eq]
        sep_step -- k := k + 1 (back-edge)
      · have heq : as[i]'hi_lt = bs[j]'hj_lt := by wr_omega
        sep_step -- mem[pOut + k] := va
        sep_step -- i := i + 1
        sep_step -- j := j + 1
        sep_apply (show Assn.list pOut acc * (pOut + acc.length ↦ as[i]'hi_lt) =
          Assn.list pOut (acc ++ [as[i]'hi_lt]) from by rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
        sep_apply (show Assn.block (pOut + (acc.length + 1)) (cap - (acc.length + 1)) =
          Assn.block (pOut + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by simp)
        have hinv' : TdSortedUnionInv as bs (i + 1) (j + 1) (acc ++ [as[i]'hi_lt]) := by
          rw [TdSortedUnionInv_def]
          refine ⟨by wr_omega, by wr_omega, by simp; wr_omega, ?_⟩
          rw [List.append_assoc, List.singleton_append, ← sortedUnion_step_eq hi_lt hj_lt heq, hacc_eq]
        sep_step -- k := k + 1 (back-edge)
  · -- After Loop 1: `i = as.length ∨ j = bs.length`
    rw [TdSortedUnionInv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, hacc_le, hacc_eq⟩
    have hdone : i = as.length ∨ j = bs.length := by
      by_cases hi : i < as.length
      · by_cases hj : j < bs.length
        · simp [hi, hj] at hcond
        · right; wr_omega
      · left; wr_omega
    -- Loop 2: drain remaining `as`
    sep_while (fun st : ℕ × List ℕ × ℕ =>
      (⟨[pa, as.length, pb, bs.length, pOut, st.1, j, st.2.1.length, st.2.2, vb0],
        TdSortedUnionInv as bs st.1 j st.2.1 ∧ (st.1 = as.length ∨ j = bs.length),
        50 * ((as.length - st.1) + (bs.length - j)) + 30,
        [Assn.list pa as, Assn.list pb bs,
         Assn.list pOut st.2.1, Assn.block (pOut + st.2.1.length) (cap - st.2.1.length)]⟩ : SInv))
      (fun st => as.length - st.1)
      from (i, acc, va0)
      with ⟨i2, acc2, va2⟩
    · rw [TdSortedUnionInv_def] at hinv
      rcases hinv with ⟨hi2_le, hj_le2, hacc2_le, heq2⟩
      have hi2_lt : i2 < as.length := by wr_omega
      have hj_eq : j = bs.length := by
        rcases hinv_1 with h1 | h2
        · wr_omega
        · exact h2
      have hacc2_lt : acc2.length < cap := by wr_omega
      have hpai_ws : pa + i2 < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hpoutk_ws : pOut + acc2.length < 2 ^ ws := by have := hpOut_end (by wr_omega); wr_omega
      sep_step -- va := mem[pa + i]
      sep_apply (block_pop_one_cell hacc2_lt)
      sep_apply (block_one_eq_iSup_ptsto (pOut + acc2.length))
      sep_step -- mem[pOut + k] := va
      sep_step -- i := i + 1
      sep_apply (show Assn.list pOut acc2 * (pOut + acc2.length ↦ as[i2]'hi2_lt) =
        Assn.list pOut (acc2 ++ [as[i2]'hi2_lt]) from by rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
      sep_apply (show Assn.block (pOut + (acc2.length + 1)) (cap - (acc2.length + 1)) =
        Assn.block (pOut + (acc2 ++ [as[i2]'hi2_lt]).length) (cap - (acc2 ++ [as[i2]'hi2_lt]).length) from by simp)
      have hinv2' : TdSortedUnionInv as bs (i2 + 1) j (acc2 ++ [as[i2]'hi2_lt]) := by
        rw [TdSortedUnionInv_def]
        refine ⟨by wr_omega, hj_le2, by simp; wr_omega, ?_⟩
        rw [hj_eq, List.drop_length, sortedUnion_nil_right] at heq2 ⊢
        rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi2_lt, heq2]
      sep_step -- k := k + 1 (back-edge)
    · rw [TdSortedUnionInv_def] at hinv
      rcases hinv with ⟨hi2_le, hj_le2, hacc2_le, heq2⟩
      have hi2_eq : i2 = as.length := by wr_omega
      -- Loop 3: drain remaining `bs`
      sep_while (fun st : ℕ × List ℕ × ℕ =>
        (⟨[pa, as.length, pb, bs.length, pOut, i2, st.1, st.2.1.length, va2, st.2.2],
          TdSortedUnionTailBInv as bs st.1 st.2.1,
          40 * (bs.length - st.1) + 12,
          [Assn.list pa as, Assn.list pb bs,
           Assn.list pOut st.2.1, Assn.block (pOut + st.2.1.length) (cap - st.2.1.length)]⟩ : SInv))
        (fun st => bs.length - st.1)
        from (j, acc2, vb0)
        with ⟨j3, acc3, vb3⟩
      · rw [TdSortedUnionTailBInv_def] at hinv
        rcases hinv with ⟨hj3_le, hlen3, heq3⟩
        have hj3_lt : j3 < bs.length := by wr_omega
        have hacc3_lt : acc3.length < cap := by wr_omega
        have hpbj_ws : pb + j3 < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
        have hpoutk_ws : pOut + acc3.length < 2 ^ ws := by have := hpOut_end (by wr_omega); wr_omega
        sep_step -- vb := mem[pb + j]
        sep_apply (block_pop_one_cell hacc3_lt)
        sep_apply (block_one_eq_iSup_ptsto (pOut + acc3.length))
        sep_step -- mem[pOut + k] := vb
        sep_step -- j := j + 1
        sep_apply (show Assn.list pOut acc3 * (pOut + acc3.length ↦ bs[j3]'hj3_lt) =
          Assn.list pOut (acc3 ++ [bs[j3]'hj3_lt]) from by rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
        sep_apply (show Assn.block (pOut + (acc3.length + 1)) (cap - (acc3.length + 1)) =
          Assn.block (pOut + (acc3 ++ [bs[j3]'hj3_lt]).length) (cap - (acc3 ++ [bs[j3]'hj3_lt]).length) from by simp)
        have hinv3' : TdSortedUnionTailBInv as bs (j3 + 1) (acc3 ++ [bs[j3]'hj3_lt]) := by
          rw [TdSortedUnionTailBInv_def]
          refine ⟨by wr_omega, by simp; wr_omega, ?_⟩
          rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj3_lt, heq3]
        sep_step -- k := k + 1 (back-edge)
      · rw [TdSortedUnionTailBInv_def] at hinv
        rcases hinv with ⟨hj3_le, _, heq3⟩
        have hj3_eq : j3 = bs.length := by wr_omega
        rw [hj3_eq, List.drop_length, List.append_nil] at heq3
        subst heq3
        sep_step -- return k
      · rw [TdSortedUnionTailBInv_def]
        refine ⟨hj_le2, by wr_omega, ?_⟩
        rwa [hi2_eq, List.drop_length, sortedUnion_nil_left] at heq2
  · split_ifs <;> wr_omega

/-- Merges three strictly increasing sorted arrays `pa[0..la)`, `pb[0..lb)`, `pc[0..lc)` into
`pOut` using scratch buffer `pTmp` of size `la + lb` (`O(la + lb + lc + 1)`). -/
wram_def tdSortedUnion3 (u2P : ℕ) (pa, la, pb, lb, pc, lc, pTmp, pOut) {
  lab := u2P(pa, la, pb, lb, pTmp)
  k := u2P(pTmp, lab, pc, lc, pOut)
  return k
}

def tdSortedUnion3Spec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (as, bs, cs, capTmp, capOut) args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ) (pTmp : ℕ) (pOut : ℕ),
      ⌜args = [pa, as.length, pb, bs.length, pc, cs.length, pTmp, pOut] ∧
        as.Pairwise (· < ·) ∧ bs.Pairwise (· < ·) ∧ cs.Pairwise (· < ·) ∧
        as.length + bs.length ≤ capTmp ∧
        as.length + bs.length + cs.length ≤ capOut ∧
        capTmp + capOut + 32 < 2 ^ ws⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.list pc cs *
      Assn.block pTmp capTmp * Assn.block pOut capOut
  post := fun (as, bs, cs, capTmp, capOut) args k =>
    ⨆ (pa : ℕ) (pb : ℕ) (pc : ℕ) (pTmp : ℕ) (pOut : ℕ),
      let u := sortedUnion (sortedUnion as bs) cs
      ⌜args = [pa, as.length, pb, bs.length, pc, cs.length, pTmp, pOut] ∧ k = u.length⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.list pc cs *
      Assn.block pTmp capTmp *
      Assn.list pOut u * Assn.block (pOut + u.length) (capOut - u.length)

private lemma list_block_le_block_u3 {p cap : ℕ} {l : List ℕ} (hle : l.length ≤ cap) :
    Assn.list p l * Assn.block (p + l.length) (cap - l.length) ≤ Assn.block p cap := by
  calc Assn.list p l * Assn.block (p + l.length) (cap - l.length)
      ≤ Assn.block p l.length * Assn.block (p + l.length) (cap - l.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
    _ = Assn.block p (l.length + (cap - l.length)) := (Assn.block_add p l.length (cap - l.length)).symm
    _ = Assn.block p cap := by rw [Nat.add_sub_of_le hle]

theorem tdSortedUnion3_meets {ws : ℕ} {prog : Program} {f u2P : ℕ}
    {Tu2 : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdSortedUnion3 u2P))
    (hu2 : Meets ws prog u2P ((tdSortedUnion2Spec ws).withCost fun (as, bs, _) _ => Tu2 as.length bs.length))
    (hmono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → Tu2 a₁ b₁ ≤ Tu2 a₂ b₂) :
    Meets ws prog f ((tdSortedUnion3Spec ws).withCost fun (as, bs, cs, _, _) _ =>
      Tu2 as.length bs.length + Tu2 (as.length + bs.length) cs.length + 30) := by
  sep_enter ⟨as, bs, cs, capTmp, capOut⟩ with hpa hpb hpc htmp hout hws
  sep_words
  have hab_pw : (sortedUnion as bs).Pairwise (· < ·) := sortedUnion_pairwise_lt as bs hpa hpb
  have hab_len : (sortedUnion as bs).length ≤ as.length + bs.length := sortedUnion_length_le as bs
  sep_step from (as, bs, capTmp)
  sep_step from (sortedUnion as bs, cs, capOut)
  sep_apply (list_block_le_block_u3 (p := pTmp) (l := sortedUnion as bs) (le_trans hab_len htmp))
  have hTle : (Tu2 (sortedUnion as bs).length cs.length : ℤ) ≤ Tu2 (as.length + bs.length) cs.length :=
    Nat.cast_le.mpr (hmono _ _ _ _ hab_len le_rfl)
  sep_step -- return k

end WramSortedUnion

/-! ## Section 3: Verified Word-RAM Rake-and-Compress Passes (`rcPassRake`, `rcPassCompress`) -/

section WramRCPasses

/-- Pure model of `rcPassRake` over `active[0..i)`: marks each non-root active leaf `u` with
`role[u] = 1` and its parent `p` with `role[p] = 2`, `partner[p] = u` (at most one leaf per parent). -/
def rcRakeStep (m : ℕ) (cPar cLeft cRight active : List ℕ) :
    ℕ → List ℕ × List ℕ
  | 0 => (List.replicate m 0, List.replicate m m)
  | i + 1 =>
      let (role, partner) := rcRakeStep m cPar cLeft cRight active i
      let u := active.getD i m
      let lu := cLeft.getD u m
      let ru := cRight.getD u m
      let pu := cPar.getD u m
      if lu = m ∧ ru = m ∧ pu < m then
        if role.getD pu 0 = 0 then
          ((role.set pu 2).set u 1, partner.set pu u)
        else (role, partner)
      else (role, partner)

lemma rcRakeStep_length (m : ℕ) (cPar cLeft cRight active : List ℕ) (i : ℕ) :
    (rcRakeStep m cPar cLeft cRight active i).1.length = m ∧
    (rcRakeStep m cPar cLeft cRight active i).2.length = m := by
  induction i with
  | zero => simp [rcRakeStep]
  | succ i ih =>
    dsimp only [rcRakeStep]
    split_ifs <;> simp [ih.1, ih.2]

/-- Pure model of `rcPassCompress` over `active[0..i)`: greedily matches disjoint `deg1` edges
`(u, v)` with `role[u] = 0 ∧ role[v] = 0`, setting `role[u] = 3`, `partner[u] = v`, `role[v] = 4`. -/
def rcCompressStep (m : ℕ) (cLeft cRight active : List ℕ) (role0 partner0 : List ℕ) :
    ℕ → List ℕ × List ℕ
  | 0 => (role0, partner0)
  | i + 1 =>
      let (role, partner) := rcCompressStep m cLeft cRight active role0 partner0 i
      let u := active.getD i m
      if role.getD u 0 = 0 then
        let lu := cLeft.getD u m
        let ru := cRight.getD u m
        let v := if lu < m ∧ ru = m then lu else if lu = m ∧ ru < m then ru else m
        if v < m then
          if role.getD v 0 = 0 then
            ((role.set u 3).set v 4, partner.set u v)
          else (role, partner)
        else (role, partner)
      else (role, partner)

lemma rcCompressStep_length (m : ℕ) (cLeft cRight active role0 partner0 : List ℕ)
    (h1 : role0.length = m) (h2 : partner0.length = m) (i : ℕ) :
    (rcCompressStep m cLeft cRight active role0 partner0 i).1.length = m ∧
    (rcCompressStep m cLeft cRight active role0 partner0 i).2.length = m := by
  induction i with
  | zero => exact ⟨h1, h2⟩
  | succ i ih =>
    dsimp only [rcCompressStep]
    split_ifs <;> simp [ih.1, ih.2]

/-- Deterministic Word-RAM Rake marking pass (`O(alive + 1)`):
assumes `role[0..m)` is zero-initialized and `partner[0..m)` is initialized to `m`;
scans `active[0..alive)` and marks one leaf child per parent that has a leaf child. -/
wram_def rcPassRake (pPar, pLeft, pRight, pAct, alive, m, pRole, pPartner) {
  i := 0
  while i < alive {
    u := mem[pAct + i]
    lu := mem[pLeft + u]
    ru := mem[pRight + u]
    pu := mem[pPar + u]
    if (lu == m) * (ru == m) * (pu < m) {
      rp := mem[pRole + pu]
      if rp == 0 {
        mem[pRole + pu] := 2
        mem[pRole + u] := 1
        mem[pPartner + pu] := u
      }
    }
    i := i + 1
  }
  return 0
}

/-- Returns the unique child `< m` if exactly one of `(lu, ru)` is `< m`, else `m` (`O(1)`). -/
wram_def rcUniqueChild (lu, ru, m) {
  if lu < m {
    if ru == m {
      return lu
    }
    return m
  } else {
    if ru < m {
      return ru
    }
    return m
  }
}

def rcUniqueChildVal (lu ru m : ℕ) : ℕ :=
  if lu < m ∧ ru = m then lu else if lu = m ∧ ru < m then ru else m

def rcUniqueChildSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (lu, ru, m) args =>
    ⌜args = [lu, ru, m] ∧ lu ≤ m ∧ ru ≤ m ∧ 1 < 2 ^ ws⌝
  post := fun (lu, ru, m) args v =>
    ⌜args = [lu, ru, m] ∧ v = rcUniqueChildVal lu ru m⌝

theorem rcUniqueChild_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rcUniqueChild) :
    Meets ws prog f ((rcUniqueChildSpec ws).withCost fun _ _ => 30) := by
  sep_enter ⟨lu, ru, m⟩ with hlu hru h1_ws
  sep_step -- if lu < m
  · sep_step -- if ru == m
    · have hv : lu = rcUniqueChildVal lu ru m := by simp [rcUniqueChildVal, hcond, hcond_1]
      sep_step -- return lu
    · have hv : m = rcUniqueChildVal lu ru m := by simp [rcUniqueChildVal, hcond, hcond_1]; wr_omega
      sep_step -- skip
      sep_step -- return m
  · have hlu_eq : lu = m := by wr_omega
    sep_step -- if ru < m
    · have hv : ru = rcUniqueChildVal lu ru m := by simp [rcUniqueChildVal, hlu_eq, hcond_1]
      sep_step -- return ru
    · have hv : m = rcUniqueChildVal lu ru m := by simp [rcUniqueChildVal, hlu_eq, hcond_1]
      sep_step -- skip
      sep_step -- return m

/-- Deterministic Word-RAM Compress marking pass (`O(alive + 1)`):
scans `active[0..alive)` and greedily matches disjoint untouched `deg1` edges `(u, v)`. -/
wram_def rcPassCompress (ucP : ℕ) (pLeft, pRight, pAct, alive, m, pRole, pPartner) {
  i := 0
  while i < alive {
    u := mem[pAct + i]
    ru0 := mem[pRole + u]
    if ru0 == 0 {
      lu := mem[pLeft + u]
      ru := mem[pRight + u]
      v := ucP(lu, ru, m)
      if v < m {
        rv := mem[pRole + v]
        if rv == 0 {
          mem[pRole + u] := 3
          mem[pRole + v] := 4
          mem[pPartner + u] := v
        }
      }
    }
    i := i + 1
  }
  return 0
}

/-- Input bundle for `rcPassRakeSpec`. -/
structure RcRakeIn where
  m : ℕ
  alive : ℕ
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ
  active : List ℕ

def rcPassRakeSpec (ws : ℕ) : Spec RcRakeIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ),
      ⌜args = [pPar, pLeft, pRight, pAct, d.alive, d.m, pRole, pPartner] ∧
        d.alive ≤ d.active.length ∧
        d.cPar.length = d.m ∧ d.cLeft.length = d.m ∧ d.cRight.length = d.m ∧
        (∀ i < d.alive, d.active.getD i d.m < d.m) ∧
        (∀ u < d.m, d.cPar.getD u d.m ≤ d.m) ∧
        d.m + d.alive + 16 < 2 ^ ws⌝ *
      Assn.list pPar d.cPar * Assn.list pLeft d.cLeft * Assn.list pRight d.cRight *
      Assn.list pAct d.active *
      Assn.list pRole (List.replicate d.m 0) * Assn.list pPartner (List.replicate d.m d.m)
  post := fun d args r =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ),
      let res := rcRakeStep d.m d.cPar d.cLeft d.cRight d.active d.alive
      ⌜args = [pPar, pLeft, pRight, pAct, d.alive, d.m, pRole, pPartner] ∧ r = 0⌝ *
      Assn.list pPar d.cPar * Assn.list pLeft d.cLeft * Assn.list pRight d.cRight *
      Assn.list pAct d.active *
      Assn.list pRole res.1 * Assn.list pPartner res.2

set_option maxHeartbeats 500000 in
theorem rcPassRake_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rcPassRake) :
    Meets ws prog f ((rcPassRakeSpec ws).withCost fun d _ => 85 * d.alive + 30) := by
  sep_enter d with halive hplen hllen hrlen hact hpar hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pPar, pLeft, pRight, pAct, d.alive, d.m, pRole, pPartner,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      st.1 ≤ d.alive,
      85 * (d.alive - st.1) + 12,
      [Assn.list pPar d.cPar, Assn.list pLeft d.cLeft, Assn.list pRight d.cRight,
       Assn.list pAct d.active,
       Assn.list pRole (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active st.1).1,
       Assn.list pPartner (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active st.1).2]⟩ : SInv))
    (fun st => d.alive - st.1)
    from (0, 0, 0, 0, 0, 0)
    with ⟨i, u0, lu0, ru0, pu0, rp0⟩
  · have hi_lt : i < d.alive := by wr_omega
    have hi_act : i < d.active.length := by wr_omega
    wr_set u := d.active.getD i d.m
    have hu_get : d.active[i]'hi_act = u := by simp [u, hi_act]
    have hu_lt : u < d.m := hact i hi_lt
    have hm_pos : 0 < d.m := by wr_omega
    have hrep0_len : (List.replicate d.m 0).length = d.m := List.length_replicate
    have hrepm_len : (List.replicate d.m d.m).length = d.m := List.length_replicate
    have hrole_len := (rcRakeStep_length d.m d.cPar d.cLeft d.cRight d.active i).1
    have hpart_len := (rcRakeStep_length d.m d.cPar d.cLeft d.cRight d.active i).2
    have hact_ws : pAct + i < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hl_ws : pLeft + u < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hr_ws : pRight + u < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hp_ws : pPar + u < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hru_ws : pRole + u < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    wr_set lu := d.cLeft.getD u d.m
    wr_set ru := d.cRight.getD u d.m
    wr_set pu := d.cPar.getD u d.m
    have hlu_get : d.cLeft[u]'(by wr_omega) = lu := by simp [lu, show u < d.cLeft.length by wr_omega]
    have hru_get : d.cRight[u]'(by wr_omega) = ru := by simp [ru, show u < d.cRight.length by wr_omega]
    have hpu_get : d.cPar[u]'(by wr_omega) = pu := by simp [pu, show u < d.cPar.length by wr_omega]
    sep_step -- u := mem[pAct + i]
    try subst u_1
    sep_step -- lu := mem[pLeft + u]
    try subst lu_1
    sep_step -- ru := mem[pRight + u]
    try subst ru_1
    sep_step -- pu := mem[pPar + u]
    try subst pu_1
    sep_step -- if (lu == m) * (ru == m) * (pu < m)
    · simp only [hu_get] at hcond_1
      have hc_all : lu = d.m ∧ ru = d.m ∧ pu < d.m := by
        rw [← hlu_get, ← hru_get, ← hpu_get]
        refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; simp [h] at hcond_1)
      have hpu_lt : pu < d.m := hc_all.2.2
      have hpu_eq' : d.cPar[d.active[i]'hi_act]'(by wr_omega) = pu := by simpa [hu_get] using hpu_get
      have hrp_ws : pRole + pu < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hpp_ws : pPartner + pu < 2 ^ ws := by have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      wr_set rcur := (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active i).1
      wr_set pcur := (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active i).2
      have hpu_rcur : d.cPar[d.active[i]'hi_act]'(by wr_omega) < rcur.length := by rw [hpu_eq', hrole_len]; exact hpu_lt
      have hrp_get : rcur[pu]'(by wr_omega) = rcur.getD pu 0 := by simp [List.getD, show pu < rcur.length by wr_omega]
      sep_step -- seq_assoc
      sep_step -- rp := mem[pRole + pu]
      try subst rp
      sep_step -- if rp == 0
      · have hrp0 : rcur.getD pu 0 = 0 := by
          rw [← hrp_get]; simpa [hu_get, hpu_get] using hcond_2
        sep_step -- seq_assoc
        sep_step -- mem[pRole + pu] := 2
        sep_step -- seq_assoc
        sep_step -- mem[pRole + u] := 1
        sep_step -- mem[pPartner + pu] := u
        have hstep_eq : rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1) =
            ((rcur.set pu 2).set u 1, pcur.set pu u) := by
          dsimp only [rcRakeStep]; simp only [u, lu, ru, pu, rcur, pcur, hc_all, and_self, hrp0, ↓reduceIte]
        sep_apply (show Assn.list pRole ((rcur.set (d.cPar[d.active[i]'hi_act]'(by wr_omega)) 2).set (d.active[i]'hi_act) 1) =
          Assn.list pRole (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1)).1 from by
          simp only [hstep_eq, hu_get, hpu_get])
        sep_apply (show Assn.list pPartner (pcur.set (d.cPar[d.active[i]'hi_act]'(by wr_omega)) (d.active[i]'hi_act)) =
          Assn.list pPartner (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1)).2 from by
          simp only [hstep_eq, hu_get, hpu_get])
        sep_step -- i := i + 1
      · have hrp_ne : rcur.getD pu 0 ≠ 0 := by
          rw [← hrp_get]; simpa [hu_get, hpu_get] using hcond_2
        sep_step -- skip
        have hstep_eq : rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1) = (rcur, pcur) := by
          dsimp only [rcRakeStep]; simp only [u, lu, ru, pu, rcur, pcur, hc_all, and_self, hrp_ne, ↓reduceIte]
        sep_apply (show Assn.list pRole rcur =
          Assn.list pRole (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1)).1 from by rw [hstep_eq])
        sep_apply (show Assn.list pPartner pcur =
          Assn.list pPartner (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1)).2 from by rw [hstep_eq])
        sep_step -- i := i + 1
    · simp only [hu_get] at hcond_1
      have hnc : ¬ (lu = d.m ∧ ru = d.m ∧ pu < d.m) := by
        intro hc
        have h1 : d.cLeft[u]'(by wr_omega) = d.m := hlu_get.trans hc.1
        have h2 : d.cRight[u]'(by wr_omega) = d.m := hru_get.trans hc.2.1
        have h3 : d.cPar[u]'(by wr_omega) < d.m := hpu_get.symm ▸ hc.2.2
        simp [h1, h2, h3] at hcond_1
      sep_step -- skip
      have hstep_eq : rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1) =
          rcRakeStep d.m d.cPar d.cLeft d.cRight d.active i := by
        dsimp only [rcRakeStep]; simp only [u, lu, ru, pu, hnc, ↓reduceIte]
      sep_apply (show Assn.list pRole (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active i).1 =
        Assn.list pRole (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1)).1 from by rw [hstep_eq])
      sep_apply (show Assn.list pPartner (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active i).2 =
        Assn.list pPartner (rcRakeStep d.m d.cPar d.cLeft d.cRight d.active (i + 1)).2 from by rw [hstep_eq])
      sep_step -- i := i + 1
    · split_ifs <;> wr_omega
    · split_ifs <;> wr_omega
  · have hi_eq : i = d.alive := by wr_omega
    subst hi_eq
    sep_step -- return 0

/-- Input bundle for `rcPassCompressSpec`. -/
structure RcCompressIn where
  m : ℕ
  alive : ℕ
  cLeft : List ℕ
  cRight : List ℕ
  active : List ℕ
  role0 : List ℕ
  partner0 : List ℕ

def rcPassCompressSpec (ws : ℕ) : Spec RcCompressIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ),
      ⌜args = [pLeft, pRight, pAct, d.alive, d.m, pRole, pPartner] ∧
        d.alive ≤ d.active.length ∧
        d.cLeft.length = d.m ∧ d.cRight.length = d.m ∧
        d.role0.length = d.m ∧ d.partner0.length = d.m ∧
        (∀ i < d.alive, d.active.getD i d.m < d.m) ∧
        (∀ u < d.m, d.cLeft.getD u d.m ≤ d.m ∧ d.cRight.getD u d.m ≤ d.m) ∧
        d.m + d.alive + 16 < 2 ^ ws⌝ *
      Assn.list pLeft d.cLeft * Assn.list pRight d.cRight *
      Assn.list pAct d.active * Assn.list pRole d.role0 * Assn.list pPartner d.partner0
  post := fun d args r =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ),
      let res := rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 d.alive
      ⌜args = [pLeft, pRight, pAct, d.alive, d.m, pRole, pPartner] ∧ r = 0⌝ *
      Assn.list pLeft d.cLeft * Assn.list pRight d.cRight *
      Assn.list pAct d.active * Assn.list pRole res.1 * Assn.list pPartner res.2

theorem rcPassCompress_meets {ws : ℕ} {prog : Program} {f ucP : ℕ} {Tuc : ℕ}
    (hp : prog.procs[f]? = some (rcPassCompress ucP))
    (huc : Meets ws prog ucP ((rcUniqueChildSpec ws).withCost fun _ _ => Tuc)) :
    Meets ws prog f ((rcPassCompressSpec ws).withCost fun d _ => d.alive * (Tuc + 90) + 30) := by
  sep_enter d with halive hllen hrlen hrl0 hpl0 hact hch hws
  sep_words
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pLeft, pRight, pAct, d.alive, d.m, pRole, pPartner,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      st.1 ≤ d.alive,
      (d.alive - st.1) * (Tuc + 90) + 12,
      [Assn.list pLeft d.cLeft, Assn.list pRight d.cRight, Assn.list pAct d.active,
       Assn.list pRole (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 st.1).1,
       Assn.list pPartner (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 st.1).2]⟩ : SInv))
    (fun st => d.alive - st.1)
    from (0, 0, 0, 0, 0, 0, 0)
    with ⟨i, u0, ru00, lu0, ru0, v0, rv0⟩
  · have hi_lt : i < d.alive := by wr_omega
    have hi_act : i < d.active.length := by wr_omega
    wr_set u := d.active.getD i d.m
    have hu_get : d.active[i]'hi_act = u := by simp [u, hi_act]
    have hu_lt : u < d.m := hact i hi_lt
    have hm_pos : 0 < d.m := by wr_omega
    wr_set rcur := (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 i).1
    wr_set pcur := (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 i).2
    have hrole_len : rcur.length = d.m := (rcCompressStep_length d.m d.cLeft d.cRight d.active d.role0 d.partner0 hrl0 hpl0 i).1
    have hpart_len : pcur.length = d.m := (rcCompressStep_length d.m d.cLeft d.cRight d.active d.role0 d.partner0 hrl0 hpl0 i).2
    have hact_ws : pAct + i < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hl_ws : pLeft + u < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hr_ws : pRight + u < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hru_ws : pRole + u < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpu_ws : pPartner + u < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hru0_get : rcur[u]'(by wr_omega) = rcur.getD u 0 := by simp [List.getD, show u < rcur.length by wr_omega]
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    sep_step -- u := mem[pAct + i]
    try subst u_1
    sep_step -- ru0 := mem[pRole + u]
    try subst ru0_1
    sep_step -- if ru0 == 0
    · have hru0_eq : rcur.getD u 0 = 0 := by rw [← hru0_get]; simpa [hu_get] using hcond_1
      wr_set lu := d.cLeft.getD u d.m
      wr_set ru := d.cRight.getD u d.m
      have hlu_get : d.cLeft[u]'(by wr_omega) = lu := by simp [lu, show u < d.cLeft.length by wr_omega]
      have hru_get : d.cRight[u]'(by wr_omega) = ru := by simp [ru, show u < d.cRight.length by wr_omega]
      have hlu_le : lu ≤ d.m := (hch u hu_lt).1
      have hru_le : ru ≤ d.m := (hch u hu_lt).2
      sep_step -- seq_assoc
      sep_step -- lu := mem[pLeft + u]
      try subst lu_1
      sep_step -- seq_assoc
      sep_step -- ru := mem[pRight + u]
      try subst ru_1
      sep_step -- seq_assoc
      sep_step from (lu, ru, d.m)
      wr_set v := rcUniqueChildVal lu ru d.m
      subst hv
      sep_step -- if v < m
      · have hv_lt : v < d.m := hcond_2
        have hrv_ws : pRole + v < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
        have hrv_get : rcur[v]'(by wr_omega) = rcur.getD v 0 := by simp [List.getD, show v < rcur.length by wr_omega]
        sep_step -- seq_assoc
        sep_step -- rv := mem[pRole + v]
        sep_step -- if rv == 0
        · have hrv0 : rcur.getD v 0 = 0 := by rw [← hrv_get]; exact hcond_3
          sep_step -- seq_assoc
          sep_step -- mem[pRole + u] := 3
          sep_step -- seq_assoc
          sep_step -- mem[pRole + v] := 4
          sep_step -- mem[pPartner + u] := v
          have hstep_eq : rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1) =
              ((rcur.set u 3).set v 4, pcur.set u v) := by
            change (if rcur.getD u 0 = 0 then
              if v < d.m then if rcur.getD v 0 = 0 then ((rcur.set u 3).set v 4, pcur.set u v) else (rcur, pcur)
              else (rcur, pcur) else (rcur, pcur)) = _
            simp only [hru0_eq, hv_lt, hrv0, ↓reduceIte]
          sep_apply (show Assn.list pRole ((rcur.set (d.active[i]'hi_act) 3).set v 4) =
            Assn.list pRole (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).1 from by
            rw [hstep_eq, hu_get])
          sep_apply (show Assn.list pPartner (pcur.set (d.active[i]'hi_act) v) =
            Assn.list pPartner (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).2 from by
            rw [hstep_eq, hu_get])
          sep_step -- i := i + 1
        · have hrv_ne : rcur.getD v 0 ≠ 0 := by rw [← hrv_get]; exact hcond_3
          sep_step -- skip
          have hstep_eq : rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1) = (rcur, pcur) := by
            change (if rcur.getD u 0 = 0 then
              if v < d.m then if rcur.getD v 0 = 0 then ((rcur.set u 3).set v 4, pcur.set u v) else (rcur, pcur)
              else (rcur, pcur) else (rcur, pcur)) = _
            simp only [hru0_eq, hv_lt, hrv_ne, ↓reduceIte]
          sep_apply (show Assn.list pRole rcur =
            Assn.list pRole (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).1 from by rw [hstep_eq])
          sep_apply (show Assn.list pPartner pcur =
            Assn.list pPartner (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).2 from by rw [hstep_eq])
          sep_step -- i := i + 1
      · have hv_nlt : ¬ v < d.m := by wr_omega
        sep_step -- skip
        have hstep_eq : rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1) = (rcur, pcur) := by
          change (if rcur.getD u 0 = 0 then
            if v < d.m then if rcur.getD v 0 = 0 then ((rcur.set u 3).set v 4, pcur.set u v) else (rcur, pcur)
            else (rcur, pcur) else (rcur, pcur)) = _
          simp only [hru0_eq, hv_nlt, ↓reduceIte]
        sep_apply (show Assn.list pRole rcur =
          Assn.list pRole (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).1 from by rw [hstep_eq])
        sep_apply (show Assn.list pPartner pcur =
          Assn.list pPartner (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).2 from by rw [hstep_eq])
        sep_step -- i := i + 1
    · have hru0_ne : rcur.getD u 0 ≠ 0 := by rw [← hru0_get]; simpa [hu_get] using hcond_1
      sep_step -- skip
      have hstep_eq : rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1) = (rcur, pcur) := by
        dsimp only [rcCompressStep]
        simp only [u, rcur, pcur, hru0_ne, ↓reduceIte]
      sep_apply (show Assn.list pRole rcur =
        Assn.list pRole (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).1 from by rw [hstep_eq])
      sep_apply (show Assn.list pPartner pcur =
        Assn.list pPartner (rcCompressStep d.m d.cLeft d.cRight d.active d.role0 d.partner0 (i + 1)).2 from by rw [hstep_eq])
      sep_step -- i := i + 1
  · have hi_eq : i = d.alive := by wr_omega
    subst hi_eq
    sep_step -- return 0

end WramRCPasses

end MinorDecomp.Dyn
