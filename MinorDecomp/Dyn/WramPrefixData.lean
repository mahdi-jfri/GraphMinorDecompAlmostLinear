module

public import MinorDecomp.Dyn.Automata
public import MinorDecomp.Dyn.PrefixUpdate
public import MinorDecomp.Dyn.WramClosureCore

/-!
# Flat-Array Annotated Binary Tree Decomposition & Node Recompute (`[Dyn2023, §3, Lem 3.5, App. A.1]`)

This file defines the flat-array Word-RAM representation `FlatTD` of an annotated binary rooted
tree decomposition `(T, bag, edges)` with cached statistics (`height`, `size`, `cmpsize`, `top`,
`[Dyn2023, Lemma 3.5 & Lemma A.1]`) and cached automaton states, together with verified deterministic
Word-RAM procedures for adhesion extraction and single-node recomputation:

* **Pure math & flat-array bridge:**
  - `bagFinGraph`: canonical `FinGraph` induced by a bag and its edge annotation.
  - `sortedInter`: two-pointer intersection of strictly increasing `List ℕ` (`sortedInter_eq_finset_inter`).
  - `topNode_iff_not_mem_parent_bag`: `t = top(v) ↔ v ∈ bag(t) ∧ (∀ p, parent(t) = some p → v ∉ bag(p))`.
  - `card_sdiff_adhesion_eq`: `(bag t \ adhesion t).card = (bag t).card - (adhesion t).card`.
  - `flatRow`, `flatSetRow`, `assn_flat_split_row`, `assn_flat_set_row`, `assn_flat_split_three_rows`.
  - `FlatTD`, `FlatTD.Represents` (connecting `FlatTD` to an
    `AnnotatedTD V` and the unique run of any symmetric `DetTDAutomaton`).
* **Verified deterministic Word-RAM procedures (`prefixDataMod`):**
  - `tdSortedInter`: computes `(A ∩ B).sort (· ≤ ·)` in `O(|A| + |B| + 1)`.
  - `tdAdhesion`: computes `adhesion(x).sort (· ≤ ·)` from `parent`, `bagLen`, `bag` in `O(ℓ + 1)`.
  - `tdRecomputeStats`: recomputes `height[x]`, `size[x]`, `cmpsize[x]` (`Lemma 3.5` / `Lemma A.1`)
    in `O(ℓ + 1)`.
  - `TDAutEvalSpec` & `tdRecomputeNode`: generic single-node recomputation calling any verified
    deterministic automaton transition evaluator `evalP` (such as `clEval` or `witEval`) in
    `O(T_eval + ℓ + 1)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Math Helpers (`bagFinGraph`, `sortedInter`, `topNode`, `flatRow`) -/

section PrefixDataMath

/-- Canonical `FinGraph` formed from a bag `B` and edge annotation `E` (filtering to non-diagonal
edges with both endpoints in `B`). -/
noncomputable def bagFinGraph (B : Finset ℕ) (E : Finset (Sym2 ℕ)) : FinGraph where
  verts := B
  edges := E.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ B

lemma bagFinGraph_isCanonical (B : Finset ℕ) (E : Finset (Sym2 ℕ)) :
    (bagFinGraph B E).IsCanonical := by
  intro e he
  exact (Finset.mem_filter.mp he).2

lemma bagFinGraph_edges_eq {B : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hsub : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ B) :
    (bagFinGraph B E).edges = E := by
  ext e
  simp only [bagFinGraph, Finset.mem_filter, and_iff_left_iff_imp]
  exact hsub e

/-- Characterization of `topNode`: `t = top(v)` iff `v ∈ bag(t)` and `v ∉ bag(parent(t))`
(vacuously true at the root). -/
theorem topNode_iff_not_mem_parent_bag {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) (t : V) :
    t = D.topNode hD hv ↔ v ∈ D.bag t ∧ ∀ p : V, D.tree.parent t = some p → v ∉ D.bag p := by
  constructor
  · rintro rfl
    refine ⟨D.topNode_mem_bag hD hv, fun p hp hvp => ?_⟩
    have h1 := D.topNode_depth_le hD hv hvp
    have h2 := D.tree.depth_eq_succ_of_parent hp
    wr_omega
  · rintro ⟨hvt, hnotp⟩
    by_contra hne
    have hanc : D.tree.Ancestor (D.topNode hD hv) t := D.topNode_ancestor_of_mem_bag hD hv hvt
    cases hp : D.tree.parent t with
    | none =>
      have htr : t = D.tree.root := D.tree.parent_eq_none_iff.mp hp
      exact hne (D.tree.ancestor_antisymm (htr ▸ D.tree.root_ancestor _) hanc)
    | some p =>
      have hanc_p : D.tree.Ancestor (D.topNode hD hv) p :=
        D.tree.ancestor_parent_of_ne hanc (Ne.symm hne) hp
      have hvp : v ∈ D.bag p :=
        D.mem_bag_of_ancestor_of_mem_bag hD hv hanc_p (D.tree.ancestor_of_parent hp) hvt
      exact hnotp p hp hvp

/-- Since `adhesion(t) ⊆ bag(t)`, `|bag(t) \ adhesion(t)| = |bag(t)| - |adhesion(t)|`. -/
lemma card_sdiff_adhesion_eq {V : Type*} (D : RootedTD V) (t : V) :
    (D.bag t \ D.adhesion t).card = (D.bag t).card - (D.adhesion t).card :=
  Finset.card_sdiff_of_subset (D.adhesion_subset_bag t)

/-- Two-pointer intersection of two sorted lists of natural numbers. -/
def sortedInter : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    if a < b then sortedInter as (b :: bs)
    else if b < a then sortedInter (a :: as) bs
    else a :: sortedInter as bs
termination_by as bs => as.length + bs.length

lemma sortedInter_nil_left (bs : List ℕ) : sortedInter [] bs = [] := by
  cases bs <;> simp [sortedInter]

lemma sortedInter_nil_right (as : List ℕ) : sortedInter as [] = [] := by
  cases as <;> simp [sortedInter]

lemma mem_sortedInter_iff {as bs : List ℕ}
    (ha : as.Pairwise (· < ·)) (hb : bs.Pairwise (· < ·)) {x : ℕ} :
    x ∈ sortedInter as bs ↔ x ∈ as ∧ x ∈ bs := by
  match as, bs with
  | [], _ => simp [sortedInter]
  | _ :: _, [] => simp [sortedInter]
  | a :: as, b :: bs =>
    rw [List.pairwise_cons] at ha hb
    unfold sortedInter
    split_ifs with h1 h2
    · rw [mem_sortedInter_iff ha.2 (List.pairwise_cons.mpr hb)]
      constructor
      · rintro ⟨hx1, hx2⟩; exact ⟨List.mem_cons_of_mem a hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        rcases List.mem_cons.mp hx1 with hxEq | hx1'
        · rw [hxEq] at hx2
          rcases List.mem_cons.mp hx2 with hEq | hx2'
          · wr_omega
          · have := hb.1 _ hx2'; wr_omega
        · exact ⟨hx1', hx2⟩
    · rw [mem_sortedInter_iff (List.pairwise_cons.mpr ha) hb.2]
      constructor
      · rintro ⟨hx1, hx2⟩; exact ⟨hx1, List.mem_cons_of_mem b hx2⟩
      · rintro ⟨hx1, hx2⟩
        rcases List.mem_cons.mp hx2 with hxEq | hx2'
        · rw [hxEq] at hx1
          rcases List.mem_cons.mp hx1 with hEq | hx1'
          · wr_omega
          · have := ha.1 _ hx1'; wr_omega
        · exact ⟨hx1, hx2'⟩
    · have hab : b = a := by wr_omega
      rw [hab]
      simp only [List.mem_cons, mem_sortedInter_iff ha.2 hb.2]
      constructor
      · rintro (hxEq | ⟨hx1, hx2⟩)
        · exact ⟨Or.inl hxEq, Or.inl hxEq⟩
        · exact ⟨Or.inr hx1, Or.inr hx2⟩
      · rintro ⟨hx1 | hx1, hx2 | hx2⟩
        · exact Or.inl hx1
        · exact Or.inl hx1
        · exact Or.inl hx2
        · exact Or.inr ⟨hx1, hx2⟩
termination_by as.length + bs.length

lemma sortedInter_pairwise_lt {as bs : List ℕ}
    (ha : as.Pairwise (· < ·)) (hb : bs.Pairwise (· < ·)) :
    (sortedInter as bs).Pairwise (· < ·) := by
  match as, bs with
  | [], _ => simp [sortedInter]
  | _ :: _, [] => simp [sortedInter]
  | a :: as, b :: bs =>
    rw [List.pairwise_cons] at ha hb
    unfold sortedInter
    split_ifs with h1 h2
    · exact sortedInter_pairwise_lt ha.2 (List.pairwise_cons.mpr hb)
    · exact sortedInter_pairwise_lt (List.pairwise_cons.mpr ha) hb.2
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, sortedInter_pairwise_lt ha.2 hb.2⟩
      exact ha.1 y ((mem_sortedInter_iff ha.2 hb.2).mp hy).1
termination_by as.length + bs.length

lemma sortedInter_eq_finset_inter (A B : Finset ℕ) :
    sortedInter (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) = (A ∩ B).sort (· ≤ ·) := by
  have ha : (A.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt A
  have hb : (B.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt B
  have h1 : (sortedInter (A.sort (· ≤ ·)) (B.sort (· ≤ ·))).Pairwise (· < ·) :=
    sortedInter_pairwise_lt ha hb
  have h2 : ((A ∩ B).sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt (A ∩ B)
  exact list_eq_of_pairwise_lt_mem_iff h1 h2 fun x => by
    rw [mem_sortedInter_iff ha hb, Finset.mem_sort, Finset.mem_sort, Finset.mem_sort, Finset.mem_inter]

/-! ### Row slicing on flat 2D arrays -/

/-- The `x`-th row (length `stride`) of a flat 2D array `xs`. -/
def flatRow (xs : List ℕ) (stride x : ℕ) : List ℕ :=
  (xs.drop (x * stride)).take stride

/-- Replace the `x`-th row (length `stride`) of a flat 2D array `xs` with `row`. -/
def flatSetRow (xs : List ℕ) (stride x : ℕ) (row : List ℕ) : List ℕ :=
  xs.take (x * stride) ++ row ++ xs.drop ((x + 1) * stride)

lemma flatRow_length {xs : List ℕ} {cap stride x : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) :
    (flatRow xs stride x).length = stride := by
  unfold flatRow
  rw [List.length_take, List.length_drop, hlen]
  have hmul : (x + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hx
  have hadd : x * stride + stride = (x + 1) * stride := by ring
  wr_omega

lemma flatSetRow_length {xs row : List ℕ} {cap stride x : ℕ}
    (hlen : xs.length = cap * stride) (hrow : row.length = stride) (hx : x < cap) :
    (flatSetRow xs stride x row).length = cap * stride := by
  unfold flatSetRow
  simp only [List.length_append, List.length_take, List.length_drop, hlen, hrow]
  have hmul : (x + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hx
  have hadd : x * stride + stride = (x + 1) * stride := by ring
  wr_omega

lemma flatRow_flatSetRow_self {xs row : List ℕ} {cap stride x : ℕ}
    (hlen : xs.length = cap * stride) (hrow : row.length = stride) (hx : x < cap) :
    flatRow (flatSetRow xs stride x row) stride x = row := by
  unfold flatRow flatSetRow
  have htake_len : (xs.take (x * stride)).length = x * stride := by
    rw [List.length_take, hlen]
    have : x * stride ≤ cap * stride := Nat.mul_le_mul_right stride (le_of_lt hx)
    wr_omega
  rw [List.append_assoc, List.drop_append]
  have h1 : (xs.take (x * stride)).drop (x * stride) = [] := List.drop_eq_nil_of_le (by wr_omega)
  rw [h1, List.nil_append, htake_len, Nat.sub_self, List.drop_zero,
    List.take_append_of_le_length (by wr_omega), ← hrow, List.take_length]

lemma flatRow_flatSetRow_ne {xs row : List ℕ} {cap stride x y : ℕ}
    (hlen : xs.length = cap * stride) (hrow : row.length = stride)
    (hx : x < cap) (hy : y < cap) (hne : y ≠ x) :
    flatRow (flatSetRow xs stride x row) stride y = flatRow xs stride y := by
  have htake_len : (xs.take (x * stride)).length = x * stride := by
    rw [List.length_take, hlen]
    have : x * stride ≤ cap * stride := Nat.mul_le_mul_right stride (le_of_lt hx)
    wr_omega
  apply List.ext_getElem
  · rw [flatRow_length (flatSetRow_length hlen hrow hx) hy, flatRow_length hlen hy]
  · intro i hi1 hi2
    have hist : i < stride := by
      rwa [flatRow_length hlen hy] at hi2
    have hidx_lt : y * stride + i < cap * stride := by
      have : (y + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hy
      have : y * stride + stride = (y + 1) * stride := by ring
      wr_omega
    have hget_rhs : (flatRow xs stride y)[i]'hi2 = xs[y * stride + i]'(by wr_omega) := by
      simp [flatRow]
    have hget_lhs : (flatRow (flatSetRow xs stride x row) stride y)[i]'hi1 =
        (flatSetRow xs stride x row)[y * stride + i]'(by
          rw [flatSetRow_length hlen hrow hx]; exact hidx_lt) := by
      simp [flatRow]
    rw [hget_lhs, hget_rhs]
    unfold flatSetRow
    have hpref_len : (xs.take (x * stride) ++ row).length = (x + 1) * stride := by
      rw [List.length_append, htake_len, hrow]; ring
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hylt : y * stride + i < x * stride := by
        have : (y + 1) * stride ≤ x * stride := Nat.mul_le_mul_right stride hlt
        have : y * stride + stride = (y + 1) * stride := by ring
        wr_omega
      have hylt2 : y * stride + i < (xs.take (x * stride) ++ row).length := by
        rw [hpref_len]; have : x * stride ≤ (x + 1) * stride := Nat.mul_le_mul_right stride (by wr_omega); wr_omega
      rw [List.getElem_append_left hylt2, List.getElem_append_left (by wr_omega), List.getElem_take]
    · have hyge : (x + 1) * stride ≤ y * stride + i := by
        have : (x + 1) * stride ≤ y * stride := Nat.mul_le_mul_right stride hgt
        wr_omega
      rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
      congr 1; wr_omega

/-- Split a flat 2D array `Assn.list p xs` around row `x < cap`. -/
lemma assn_flat_split_row (p : ℕ) {xs : List ℕ} {cap stride x : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) :
    Assn.list p xs =
      Assn.list p (xs.take (x * stride)) *
      Assn.list (p + x * stride) (flatRow xs stride x) *
      Assn.list (p + (x + 1) * stride) (xs.drop ((x + 1) * stride)) := by
  have h1 : x * stride ≤ cap * stride := Nat.mul_le_mul_right stride (le_of_lt hx)
  have h2 : (x + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hx
  have hadd : x * stride + stride = (x + 1) * stride := by ring
  have hxs : xs = xs.take (x * stride) ++ flatRow xs stride x ++ xs.drop ((x + 1) * stride) := by
    unfold flatRow
    conv_lhs => rw [← List.take_append_drop (x * stride) xs]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop stride (xs.drop (x * stride))]
    rw [List.drop_drop, hadd]
  conv_lhs => rw [hxs]
  rw [Assn.list_append, Assn.list_append]
  have ht1 : (xs.take (x * stride)).length = x * stride := by rw [List.length_take, hlen]; wr_omega
  have ht2 : (flatRow xs stride x).length = stride := flatRow_length hlen hx
  rw [List.length_append, ht1, ht2, hadd]

/-- Re-assemble a flat 2D array after updating row `x < cap` to `row`. -/
lemma assn_flat_set_row (p : ℕ) {xs row : List ℕ} {cap stride x : ℕ}
    (hlen : xs.length = cap * stride) (hrow : row.length = stride) (hx : x < cap) :
    Assn.list p (flatSetRow xs stride x row) =
      Assn.list p (xs.take (x * stride)) *
      Assn.list (p + x * stride) row *
      Assn.list (p + (x + 1) * stride) (xs.drop ((x + 1) * stride)) := by
  unfold flatSetRow
  rw [Assn.list_append, Assn.list_append]
  have h1 : x * stride ≤ cap * stride := Nat.mul_le_mul_right stride (le_of_lt hx)
  have ht1 : (xs.take (x * stride)).length = x * stride := by rw [List.length_take, hlen]; wr_omega
  have hadd : x * stride + stride = (x + 1) * stride := by ring
  rw [List.length_append, ht1, hrow, hadd]

/-- Split a flat 2D array around two distinct rows `a < b < cap`. -/
lemma assn_flat_split_two_lt (p : ℕ) {xs : List ℕ} {cap stride a b : ℕ}
    (hlen : xs.length = cap * stride) (hab : a < b) (hb : b < cap) :
    Assn.list p xs =
      Assn.list p (xs.take (a * stride)) *
      Assn.list (p + a * stride) (flatRow xs stride a) *
      Assn.list (p + (a + 1) * stride) ((xs.drop ((a + 1) * stride)).take ((b - (a + 1)) * stride)) *
      Assn.list (p + b * stride) (flatRow xs stride b) *
      Assn.list (p + (b + 1) * stride) (xs.drop ((b + 1) * stride)) := by
  have ha : a < cap := lt_trans hab hb
  rw [assn_flat_split_row p hlen ha]
  wr_set tail := xs.drop ((a + 1) * stride)
  have htail_len : tail.length = (cap - (a + 1)) * stride := by
    rw [List.length_drop, hlen, Nat.sub_mul]
  have hb' : b - (a + 1) < cap - (a + 1) := by wr_omega
  have hsplit := assn_flat_split_row (p + (a + 1) * stride) htail_len hb'
  have hrow_b : flatRow tail stride (b - (a + 1)) = flatRow xs stride b := by
    unfold flatRow
    rw [List.drop_drop]
    congr 2
    have : (a + 1) + (b - (a + 1)) = b := by wr_omega
    rw [← Nat.add_mul, this]
  have hdrop_b : tail.drop ((b - (a + 1) + 1) * stride) = xs.drop ((b + 1) * stride) := by
    rw [List.drop_drop]
    congr 1
    have : (a + 1) + (b - (a + 1) + 1) = b + 1 := by wr_omega
    rw [← Nat.add_mul, this]
  have haddr1 : p + (a + 1) * stride + (b - (a + 1)) * stride = p + b * stride := by
    rw [Nat.add_assoc, ← Nat.add_mul]
    have : a + 1 + (b - (a + 1)) = b := by wr_omega
    rw [this]
  have haddr2 : p + (a + 1) * stride + (b - (a + 1) + 1) * stride = p + (b + 1) * stride := by
    rw [Nat.add_assoc, ← Nat.add_mul]
    have : a + 1 + (b - (a + 1) + 1) = b + 1 := by wr_omega
    rw [this]
  rw [hrow_b, hdrop_b, haddr1, haddr2] at hsplit
  rw [hsplit]
  ac_rfl

/-- Opaque named wrapper around a frame assertion so `sep_apply` matches it by head constant. -/
irreducible_def flatFrameAtom (F : Assn) : Assn := F

/-- Helper: split a flat 2D array around two distinct rows `x ≠ y`, returning an existential frame
assertion `F` wrapped in `flatFrameAtom` so callers do not need to branch on `x < y` vs `y < x`. -/
lemma exists_frame_flat_two_rows (p : ℕ) {xs : List ℕ} {cap stride x y : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) (hy : y < cap) (hne : x ≠ y) :
    ∃ F : Assn, Assn.list p xs =
      flatFrameAtom F * Assn.list (p + x * stride) (flatRow xs stride x) *
        Assn.list (p + y * stride) (flatRow xs stride y) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨Assn.list p (xs.take (x * stride)) *
      Assn.list (p + (x + 1) * stride) ((xs.drop ((x + 1) * stride)).take ((y - (x + 1)) * stride)) *
      Assn.list (p + (y + 1) * stride) (xs.drop ((y + 1) * stride)), ?_⟩
    rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen hlt hy]; ac_rfl
  · refine ⟨Assn.list p (xs.take (y * stride)) *
      Assn.list (p + (y + 1) * stride) ((xs.drop ((y + 1) * stride)).take ((x - (y + 1)) * stride)) *
      Assn.list (p + (x + 1) * stride) (xs.drop ((x + 1) * stride)), ?_⟩
    rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen hgt hx]; ac_rfl

/-- Helper: split a flat 2D array around three pairwise distinct rows `x, y, z < cap`, returning
an existential frame assertion `F` supporting both read and write at row `x`! -/
lemma exists_frame_flat_three_rows (p : ℕ) {xs : List ℕ} {cap stride x y z : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) (hy : y < cap) (hz : z < cap)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ F : Assn,
      (Assn.list p xs =
        flatFrameAtom F * Assn.list (p + x * stride) (flatRow xs stride x) *
          Assn.list (p + y * stride) (flatRow xs stride y) *
          Assn.list (p + z * stride) (flatRow xs stride z)) ∧
      (∀ row : List ℕ, row.length = stride →
        Assn.list p (flatSetRow xs stride x row) =
          flatFrameAtom F * Assn.list (p + x * stride) row *
            Assn.list (p + y * stride) (flatRow xs stride y) *
            Assn.list (p + z * stride) (flatRow xs stride z)) := by
  -- Split `xs` at `x` first; `y` and `z` lie strictly inside `xs.take (x*stride)` or `xs.drop ((x+1)*stride)`.
  have h1 := assn_flat_split_row p hlen hx
  wr_set pref := xs.take (x * stride)
  wr_set suff := xs.drop ((x + 1) * stride)
  have hpref_len : pref.length = x * stride := by
    rw [List.length_take, hlen]
    have : x * stride ≤ cap * stride := Nat.mul_le_mul_right stride (le_of_lt hx)
    wr_omega
  have hsuff_len : suff.length = (cap - (x + 1)) * stride := by
    rw [List.length_drop, hlen, Nat.sub_mul]
  -- Extract a row `u ≠ x` from `pref` or `suff`.
  have hrow_pref : ∀ u < x, flatRow pref stride u = flatRow xs stride u := by
    intro u hu
    apply List.ext_getElem
    · rw [flatRow_length hpref_len hu, flatRow_length hlen (lt_trans hu hx)]
    · intro i hi1 hi2
      have his : i < stride := by rwa [flatRow_length hlen (lt_trans hu hx)] at hi2
      have hidx : u * stride + i < x * stride := by
        have : (u + 1) * stride ≤ x * stride := Nat.mul_le_mul_right stride hu
        have : u * stride + stride = (u + 1) * stride := by ring
        wr_omega
      simp [flatRow, pref]
  have hrow_suff : ∀ u, x < u → u < cap →
      flatRow suff stride (u - (x + 1)) = flatRow xs stride u := by
    intro u hxu huc
    unfold flatRow
    rw [List.drop_drop]
    congr 2
    have : x + 1 + (u - (x + 1)) = u := by wr_omega
    rw [← Nat.add_mul, this]
  have haddr_suff : ∀ u, x < u → p + (x + 1) * stride + (u - (x + 1)) * stride = p + u * stride := by
    intro u hxu
    rw [Nat.add_assoc, ← Nat.add_mul]
    have : x + 1 + (u - (x + 1)) = u := by wr_omega
    rw [this]
  -- Case split on whether `y` and `z` lie below or above `x`.
  rcases Nat.lt_or_gt_of_ne hxy with hxy_lt | hxy_gt <;>
    rcases Nat.lt_or_gt_of_ne hxz with hxz_lt | hxz_gt
  · -- Both `y > x` and `z > x`: both in `suff`
    obtain ⟨G, hG⟩ := exists_frame_flat_two_rows (p + (x + 1) * stride) hsuff_len
      (show y - (x + 1) < cap - (x + 1) by wr_omega) (show z - (x + 1) < cap - (x + 1) by wr_omega)
      (by wr_omega)
    rw [hrow_suff y hxy_lt hy, hrow_suff z hxz_lt hz,
      haddr_suff y hxy_lt, haddr_suff z hxz_lt] at hG
    refine ⟨Assn.list p pref * flatFrameAtom G, ?_, fun row hrow => ?_⟩
    · rw [flatFrameAtom_def, h1, hG]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_set_row p hlen hrow hx]
      change Assn.list p pref * Assn.list (p + x * stride) row * Assn.list (p + (x + 1) * stride) suff = _
      rw [hG]; ac_rfl
  · -- `y > x`, `z < x`: `y` in `suff`, `z` in `pref`
    have hsp := assn_flat_split_row p hpref_len hxz_gt
    rw [hrow_pref z hxz_gt] at hsp
    have hss := assn_flat_split_row (p + (x + 1) * stride) hsuff_len
      (show y - (x + 1) < cap - (x + 1) by wr_omega)
    rw [hrow_suff y hxy_lt hy, haddr_suff y hxy_lt] at hss
    refine ⟨Assn.list p (pref.take (z * stride)) *
      Assn.list (p + (z + 1) * stride) (pref.drop ((z + 1) * stride)) *
      Assn.list (p + (x + 1) * stride) (suff.take ((y - (x + 1)) * stride)) *
      Assn.list (p + (x + 1) * stride + (y - (x + 1) + 1) * stride) (suff.drop ((y - (x + 1) + 1) * stride)),
      ?_, fun row hrow => ?_⟩
    · rw [flatFrameAtom_def, h1, hsp, hss]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_set_row p hlen hrow hx]
      change Assn.list p pref * Assn.list (p + x * stride) row * Assn.list (p + (x + 1) * stride) suff = _
      rw [hsp, hss]; ac_rfl
  · -- `y < x`, `z > x`: `y` in `pref`, `z` in `suff`
    have hsp := assn_flat_split_row p hpref_len hxy_gt
    rw [hrow_pref y hxy_gt] at hsp
    have hss := assn_flat_split_row (p + (x + 1) * stride) hsuff_len
      (show z - (x + 1) < cap - (x + 1) by wr_omega)
    rw [hrow_suff z hxz_lt hz, haddr_suff z hxz_lt] at hss
    refine ⟨Assn.list p (pref.take (y * stride)) *
      Assn.list (p + (y + 1) * stride) (pref.drop ((y + 1) * stride)) *
      Assn.list (p + (x + 1) * stride) (suff.take ((z - (x + 1)) * stride)) *
      Assn.list (p + (x + 1) * stride + (z - (x + 1) + 1) * stride) (suff.drop ((z - (x + 1) + 1) * stride)),
      ?_, fun row hrow => ?_⟩
    · rw [flatFrameAtom_def, h1, hsp, hss]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_set_row p hlen hrow hx]
      change Assn.list p pref * Assn.list (p + x * stride) row * Assn.list (p + (x + 1) * stride) suff = _
      rw [hsp, hss]; ac_rfl
  · -- Both `y < x` and `z < x`: both in `pref`
    obtain ⟨G, hG⟩ := exists_frame_flat_two_rows p hpref_len hxy_gt hxz_gt hyz
    rw [hrow_pref y hxy_gt, hrow_pref z hxz_gt] at hG
    refine ⟨flatFrameAtom G * Assn.list (p + (x + 1) * stride) suff, ?_, fun row hrow => ?_⟩
    · rw [flatFrameAtom_def, h1, hG]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_set_row p hlen hrow hx]
      change Assn.list p pref * Assn.list (p + x * stride) row * Assn.list (p + (x + 1) * stride) suff = _
      rw [hG]; ac_rfl

/-- Split a flat 2D array around row `x` and one distinct row `y ≠ x`, supporting both read and
write at `x`. -/
lemma exists_frame_flat_two_rows_rw (p : ℕ) {xs : List ℕ} {cap stride x y : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) (hy : y < cap) (hne : x ≠ y) :
    ∃ F : Assn,
      (Assn.list p xs =
        flatFrameAtom F * Assn.list (p + x * stride) (flatRow xs stride x) *
          Assn.list (p + y * stride) (flatRow xs stride y)) ∧
      (∀ row : List ℕ, row.length = stride →
        Assn.list p (flatSetRow xs stride x row) =
          flatFrameAtom F * Assn.list (p + x * stride) row *
            Assn.list (p + y * stride) (flatRow xs stride y)) := by
  have h1 := assn_flat_split_row p hlen hx
  wr_set pref := xs.take (x * stride)
  wr_set suff := xs.drop ((x + 1) * stride)
  have hpref_len : pref.length = x * stride := by
    rw [List.length_take, hlen]
    have : x * stride ≤ cap * stride := Nat.mul_le_mul_right stride (le_of_lt hx)
    wr_omega
  have hsuff_len : suff.length = (cap - (x + 1)) * stride := by
    rw [List.length_drop, hlen, Nat.sub_mul]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hss := assn_flat_split_row (p + (x + 1) * stride) hsuff_len
      (show y - (x + 1) < cap - (x + 1) by wr_omega)
    have hrow_y : flatRow suff stride (y - (x + 1)) = flatRow xs stride y := by
      unfold flatRow; rw [List.drop_drop]; congr 2
      have : x + 1 + (y - (x + 1)) = y := by wr_omega
      rw [← Nat.add_mul, this]
    have haddr_y : p + (x + 1) * stride + (y - (x + 1)) * stride = p + y * stride := by
      rw [Nat.add_assoc, ← Nat.add_mul]
      have : x + 1 + (y - (x + 1)) = y := by wr_omega
      rw [this]
    rw [hrow_y, haddr_y] at hss
    refine ⟨Assn.list p pref *
      Assn.list (p + (x + 1) * stride) (suff.take ((y - (x + 1)) * stride)) *
      Assn.list (p + (x + 1) * stride + (y - (x + 1) + 1) * stride) (suff.drop ((y - (x + 1) + 1) * stride)),
      ?_, fun row hrow => ?_⟩
    · rw [flatFrameAtom_def, h1, hss]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_set_row p hlen hrow hx]
      change Assn.list p pref * Assn.list (p + x * stride) row * Assn.list (p + (x + 1) * stride) suff = _
      rw [hss]; ac_rfl
  · have hsp := assn_flat_split_row p hpref_len hgt
    have hrow_y : flatRow pref stride y = flatRow xs stride y := by
      apply List.ext_getElem
      · rw [flatRow_length hpref_len hgt, flatRow_length hlen hy]
      · intro i hi1 hi2
        have his : i < stride := by rwa [flatRow_length hlen hy] at hi2
        have hidx : y * stride + i < x * stride := by
          have : (y + 1) * stride ≤ x * stride := Nat.mul_le_mul_right stride hgt
          have : y * stride + stride = (y + 1) * stride := by ring
          wr_omega
        simp [flatRow, pref]
    rw [hrow_y] at hsp
    refine ⟨Assn.list p (pref.take (y * stride)) *
      Assn.list (p + (y + 1) * stride) (pref.drop ((y + 1) * stride)) *
      Assn.list (p + (x + 1) * stride) suff,
      ?_, fun row hrow => ?_⟩
    · rw [flatFrameAtom_def, h1, hsp]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_set_row p hlen hrow hx]
      change Assn.list p pref * Assn.list (p + x * stride) row * Assn.list (p + (x + 1) * stride) suff = _
      rw [hsp]; ac_rfl

/-- Encode a sorted bag `S` (`S.card ≤ B`) into a fixed-width row of `B` words (zero-padded). -/
def encodeBagRow (B : ℕ) (S : Finset ℕ) : List ℕ :=
  S.sort (· ≤ ·) ++ List.replicate (B - S.card) 0

lemma encodeBagRow_length {B : ℕ} {S : Finset ℕ} (hcard : S.card ≤ B) :
    (encodeBagRow B S).length = B := by
  unfold encodeBagRow
  rw [List.length_append, Finset.length_sort, List.length_replicate]
  wr_omega

lemma assn_encodeBagRow_split (p : ℕ) {B : ℕ} {S : Finset ℕ} :
    Assn.list p (encodeBagRow B S) =
      Assn.list p (S.sort (· ≤ ·)) *
      Assn.list (p + S.card) (List.replicate (B - S.card) 0) := by
  unfold encodeBagRow
  rw [Assn.list_append, Finset.length_sort]

/-! ### Flat-array TD state and representation predicate -/

/-- Flat-array Word-RAM representation of an annotated binary rooted tree decomposition with
cached `height`, `size`, `cmpsize`, `top`, and automaton states (`[Dyn2023, §3, App. A.1]`). -/
structure FlatTD where
  cap : ℕ
  n : ℕ
  ell : ℕ
  S : ℕ
  root : ℕ
  parent : List ℕ
  left : List ℕ
  right : List ℕ
  bagLen : List ℕ
  bag : List ℕ
  edgeMat : List ℕ
  height : List ℕ
  size : List ℕ
  cmpsize : List ℕ
  top : List ℕ
  state : List ℕ

/-- Length well-formedness of a `FlatTD`. -/
def FlatTD.WellSized (F : FlatTD) : Prop :=
  let B := F.ell + 1
  F.root < F.cap ∧
  F.parent.length = F.cap ∧
  F.left.length = F.cap ∧
  F.right.length = F.cap ∧
  F.bagLen.length = F.cap ∧
  F.bag.length = F.cap * B ∧
  F.edgeMat.length = F.cap * (B * B) ∧
  F.height.length = F.cap ∧
  F.size.length = F.cap ∧
  F.cmpsize.length = F.cap ∧
  F.top.length = F.n ∧
  F.state.length = F.cap * F.S

/-- Exact representation invariant: `F : FlatTD` represents an annotated binary tree decomposition
`AT` of `(G, Finset.range F.n)` of width `≤ F.ell`, with injective node IDs `nid : V → ℕ` in
`0 .. F.cap - 1`, exact cached `height`/`size`/`cmpsize`/`top` (`Lemma 3.5` / `Lemma A.1`), and
cached automaton states representing the canonical run `ρ` of a symmetric `DetTDAutomaton F.ell Q`
via `StateRep : Finset ℕ → Q → List ℕ → Prop`. -/
structure FlatTD.Represents {V Q : Type*} [Fintype V] [DecidableEq V]
    (F : FlatTD) (G : SimpleGraph ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G (Finset.range F.n))
    (hbin : AT.tree.IsBinary) (hw : AT.toRootedTD.WidthAtMost F.ell)
    (A : DetTDAutomaton F.ell Q) (hsym : A.IsSymmetric)
    (StateRep : Finset ℕ → Q → List ℕ → Prop)
    (nid : V → ℕ) : Prop where
  wellSized : F.WellSized
  nid_lt : ∀ v : V, nid v < F.cap
  nid_inj : Function.Injective nid
  root_eq : F.root = nid AT.tree.root
  parent_eq : ∀ v : V, F.parent.getD (nid v) F.cap =
    match AT.tree.parent v with | none => F.cap | some p => nid p
  children_eq : ∀ v : V,
    let l := F.left.getD (nid v) F.cap
    let r := F.right.getD (nid v) F.cap
    (l = F.cap → r = F.cap → AT.tree.children v = ∅) ∧
    (l < F.cap → r = F.cap → ∃ y : V, nid y = l ∧ AT.tree.children v = {y}) ∧
    (l = F.cap → r < F.cap → ∃ z : V, nid z = r ∧ AT.tree.children v = {z}) ∧
    (l < F.cap → r < F.cap → ∃ y z : V, y ≠ z ∧ nid y = l ∧ nid z = r ∧
      AT.tree.children v = {y, z}) ∧
    l ≤ F.cap ∧ r ≤ F.cap
  bagLen_eq : ∀ v : V, F.bagLen.getD (nid v) 0 = (AT.bag v).card
  bag_eq : ∀ v : V, flatRow F.bag (F.ell + 1) (nid v) = encodeBagRow (F.ell + 1) (AT.bag v)
  edgeMat_eq : ∀ v : V,
    flatRow F.edgeMat ((F.ell + 1) * (F.ell + 1)) (nid v) =
      encodeClAdj (F.ell + 1) (bagFinGraph (AT.bag v) (AT.edges v))
  height_eq : ∀ v : V, F.height.getD (nid v) 0 = AT.tree.height v
  size_eq : ∀ v : V, F.size.getD (nid v) 0 = AT.tree.size v
  cmpsize_eq : ∀ v : V, F.cmpsize.getD (nid v) 0 = (AT.component v).card
  top_eq : ∀ u (hu : u < F.n),
    F.top.getD u F.cap = nid (AT.toRootedTD.topNode hAT.1 (Finset.mem_range.mpr hu))
  state_eq : ∀ v : V,
    StateRep (AT.adhesion v)
      (A.run hsym (BoundariedTD.ofAnnotatedTD AT)
        (BG := ⟨G, Finset.range F.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ hbin v)
      (flatRow F.state F.S (nid v))

end PrefixDataMath

/-! ## Section 2: Verified Word-RAM Procedures (`tdSortedInter`, `tdAdhesion`, `tdRecomputeStats`, `tdRecomputeNode`) -/

section PrefixDataProcs

private lemma block_pop_one_pd (p k : ℕ) (h : 0 < k) :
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
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

private lemma list_block_le_block_pd {p k cap : ℕ} {l : List ℕ}
    (hlen : l.length = k) (hk : k ≤ cap) :
    Assn.list p l * Assn.block (p + k) (cap - k) ≤ Assn.block p cap := by
  conv_rhs => rw [show cap = k + (cap - k) by wr_omega, Assn.block_add]
  rw [Assn.le_def]
  rintro s c ⟨s1, s2, c1, c2, hdisj, hunion, hsum, h1, h2⟩
  exact ⟨s1, s2, c1, c2, hdisj, hunion, hsum, Assn.list_le_block hlen s1 c1 h1, h2⟩

/-! ### 1. `tdSortedInter`: two-pointer intersection of sorted lists (`O(la + lb + 1)`) -/

/-- Two-pointer intersection of two strictly increasing arrays `pa[0..la)` and `pb[0..lb)`, writing
`sortedInter` to `pout` and returning its length (`O(la + lb + 1)`). -/
wram_def tdSortedInter (pa, la, pb, lb, pout) {
  i := 0
  j := 0
  k := 0
  while (i < la) * (j < lb) {
    va := mem[pa + i]
    vb := mem[pb + j]
    if va < vb {
      i := i + 1
    } else {
      if vb < va {
        j := j + 1
      } else {
        mem[pout + k] := va
        k := k + 1
        i := i + 1
        j := j + 1
      }
    }
  }
  return k
}

def tdSortedInterSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (as, bs, cap) args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pout : ℕ),
      ⌜args = [pa, as.length, pb, bs.length, pout] ∧
        as.length ≤ cap ∧ cap + bs.length + 16 < 2 ^ ws⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.block pout cap
  post := fun (as, bs, cap) args outLen =>
    ⨆ (pa : ℕ) (pb : ℕ) (pout : ℕ),
      let res := sortedInter as bs
      ⌜args = [pa, as.length, pb, bs.length, pout] ∧ outLen = res.length⌝ *
      Assn.list pa as * Assn.list pb bs *
      Assn.list pout res * Assn.block (pout + res.length) (cap - res.length)

private irreducible_def TdSortedInterInv (as bs : List ℕ) (i j : ℕ) (acc : List ℕ) : Prop :=
  i ≤ as.length ∧ j ≤ bs.length ∧ acc.length ≤ i ∧
  acc ++ sortedInter (as.drop i) (bs.drop j) = sortedInter as bs

private lemma tdSortedInter_step_lt {as bs : List ℕ} {i j : ℕ}
    (hi : i < as.length) (hj : j < bs.length) (hlt : as[i]'hi < bs[j]'hj) :
    sortedInter (as.drop i) (bs.drop j) = sortedInter (as.drop (i + 1)) (bs.drop j) := by
  conv_lhs => rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, sortedInter]
  simp only [hlt, ↓reduceIte, ← List.drop_eq_getElem_cons hj]

private lemma tdSortedInter_step_gt {as bs : List ℕ} {i j : ℕ}
    (hi : i < as.length) (hj : j < bs.length) (hgt : bs[j]'hj < as[i]'hi) :
    sortedInter (as.drop i) (bs.drop j) = sortedInter (as.drop i) (bs.drop (j + 1)) := by
  conv_lhs => rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, sortedInter]
  have hnot : ¬ as[i]'hi < bs[j]'hj := by wr_omega
  simp only [hnot, hgt, ↓reduceIte, ← List.drop_eq_getElem_cons hi]

private lemma tdSortedInter_step_eq {as bs : List ℕ} {i j : ℕ}
    (hi : i < as.length) (hj : j < bs.length) (heq : as[i]'hi = bs[j]'hj) :
    sortedInter (as.drop i) (bs.drop j) = as[i]'hi :: sortedInter (as.drop (i + 1)) (bs.drop (j + 1)) := by
  conv_lhs => rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, sortedInter]
  have h1 : ¬ as[i]'hi < bs[j]'hj := by wr_omega
  have h2 : ¬ bs[j]'hj < as[i]'hi := by wr_omega
  simp only [h1, h2, ↓reduceIte]

theorem tdSortedInter_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdSortedInter) :
    Meets ws prog f ((tdSortedInterSpec ws).withCost fun (as, bs, _) _ => 80 * (as.length + bs.length) + 40) := by
  sep_enter ⟨as, bs, cap⟩ with hcap hws
  sep_apply (show Assn.block pout cap =
    ⨆ initO : List ℕ, ⌜initO.length = cap⌝ * Assn.list pout initO from rfl)
  sep_words
  have hcap_end : cap > 0 → pout + cap ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pout) h)
  sep_apply (show Assn.block pout cap =
    Assn.list pout ([] : List ℕ) * Assn.block (pout + ([] : List ℕ).length) (cap - ([] : List ℕ).length) from by simp)
  sep_step -- i := 0
  sep_step -- j := 0
  sep_step -- k := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pa, as.length, pb, bs.length, pout, st.1, st.2.1, st.2.2.1.length, st.2.2.2.1, st.2.2.2.2],
      TdSortedInterInv as bs st.1 st.2.1 st.2.2.1,
      80 * ((as.length - st.1) + (bs.length - st.2.1)) + 12,
      [Assn.list pa as, Assn.list pb bs,
       Assn.list pout st.2.2.1,
       Assn.block (pout + st.2.2.1.length) (cap - st.2.2.1.length)]⟩ : SInv))
    (fun st => (as.length - st.1) + (bs.length - st.2.1))
    from (0, 0, [], 0, 0)
    with ⟨i, j, acc, va0, vb0⟩
  · rw [TdSortedInterInv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, hacc_le, hacc_eq⟩
    have hi_lt : i < as.length := by
      by_contra hnot; simp only [hnot, ↓reduceIte, zero_mul] at hcond; wr_omega
    have hj_lt : j < bs.length := by
      by_contra hnot; simp only [hnot, ↓reduceIte, mul_zero] at hcond; wr_omega
    have hpa_i : pa + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpb_j : pb + j < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hj1_ws : j + 1 < 2 ^ ws := by wr_omega
    sep_step -- va := mem[pa + i]
    sep_step -- vb := mem[pb + j]
    sep_step -- if va < vb
    · have hinv' : TdSortedInterInv as bs (i + 1) j acc := by
        rw [TdSortedInterInv_def]
        refine ⟨by wr_omega, hj_le, by wr_omega, ?_⟩
        rw [← tdSortedInter_step_lt hi_lt hj_lt hcond_1]; exact hacc_eq
      sep_step -- i := i + 1
    · sep_step -- if vb < va
      · have hinv' : TdSortedInterInv as bs i (j + 1) acc := by
          rw [TdSortedInterInv_def]
          refine ⟨hi_le, by wr_omega, hacc_le, ?_⟩
          rw [← tdSortedInter_step_gt hi_lt hj_lt hcond_2]; exact hacc_eq
        sep_step -- j := j + 1
      · have hval_eq : as[i]'hi_lt = bs[j]'hj_lt := by wr_omega
        have hpout_k : pout + acc.length < 2 ^ ws := by have := hcap_end (by wr_omega); wr_omega
        have hk1_ws : acc.length + 1 < 2 ^ ws := by wr_omega
        sep_apply (block_pop_one_pd (pout + acc.length) (cap - acc.length) (by wr_omega))
        sep_step -- mem[pout + k] := va
        sep_apply (show Assn.list pout acc * Assn.list (pout + acc.length) [as[i]'hi_lt] =
          Assn.list pout (acc ++ [as[i]'hi_lt]) from (Assn.list_append _ _ _).symm)
        sep_apply (show Assn.block (pout + acc.length + 1) (cap - acc.length - 1) =
          Assn.block (pout + (acc ++ [as[i]'hi_lt]).length) (cap - (acc ++ [as[i]'hi_lt]).length) from by
          simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- k := k + 1
        sep_step -- i := i + 1
        have hinv' : TdSortedInterInv as bs (i + 1) (j + 1) (acc ++ [as[i]'hi_lt]) := by
          rw [TdSortedInterInv_def]
          refine ⟨by wr_omega, by wr_omega, by simp; wr_omega, ?_⟩
          rw [List.append_assoc, List.singleton_append, ← tdSortedInter_step_eq hi_lt hj_lt hval_eq]
          exact hacc_eq
        sep_step -- j := j + 1
  · rw [TdSortedInterInv_def] at hinv
    rcases hinv with ⟨hi_le, hj_le, _, hacc_eq⟩
    have hdone : i = as.length ∨ j = bs.length := by
      by_contra hnot
      push Not at hnot
      have h1 : i < as.length := by wr_omega
      have h2 : j < bs.length := by wr_omega
      simp only [h1, h2, ↓reduceIte] at hcond; wr_omega
    have hrem : sortedInter (as.drop i) (bs.drop j) = [] := by
      rcases hdone with rfl | rfl
      · rw [List.drop_length, sortedInter_nil_left]
      · rw [List.drop_length, sortedInter_nil_right]
    rw [hrem, List.append_nil] at hacc_eq
    subst hacc_eq
    sep_step -- return k
  · split_ifs <;> wr_omega

/-! ### 2. `tdAdhesion`: extract sorted `adhesion(x)` from flat TD (`O(B + 1)`) -/

/-- Extracts `adhesion(x).sort (· ≤ ·)` into `pOut` and returns its length (`O(B + 1)`).
If `parent[x] == cap` (root), writes nothing and returns `0`. -/
wram_def tdAdhesion (interP : ℕ) (pPar, pBagLen, pBag, cap, B, x, pOut) {
  par := mem[pPar + x]
  if par == cap {
    return 0
  } else {
    lx := mem[pBagLen + x]
    lp := mem[pBagLen + par]
    px := pBag + x * B
    pp := pBag + par * B
    k := interP(px, lx, pp, lp, pOut)
    return k
  }
}

def tdAdhesionSpec (ws : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (cap, B, x, parList, blList, bagFlat, bx, bp) args =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pOut : ℕ),
      ⌜args = [pPar, pBagLen, pBag, cap, B, x, pOut] ∧
        x < cap ∧ parList.length = cap ∧ blList.length = cap ∧ bagFlat.length = cap * B ∧
        parList.getD x cap ≤ cap ∧
        (parList.getD x cap < cap →
          parList.getD x cap ≠ x ∧
          blList.getD x 0 = bx.card ∧ bx.card ≤ B ∧
          flatRow bagFlat B x = encodeBagRow B bx ∧
          blList.getD (parList.getD x cap) 0 = bp.card ∧ bp.card ≤ B ∧
          flatRow bagFlat B (parList.getD x cap) = encodeBagRow B bp) ∧
        cap * B + 2 * B + 32 < 2 ^ ws⌝ *
      Assn.list pPar parList * Assn.list pBagLen blList * Assn.list pBag bagFlat *
      Assn.block pOut B
  post := fun (cap, B, x, parList, blList, bagFlat, bx, bp) args k =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pOut : ℕ),
      let adh : Finset ℕ := if parList.getD x cap = cap then ∅ else bx ∩ bp
      ⌜args = [pPar, pBagLen, pBag, cap, B, x, pOut] ∧ k = adh.card⌝ *
      Assn.list pPar parList * Assn.list pBagLen blList * Assn.list pBag bagFlat *
      Assn.list pOut (adh.sort (· ≤ ·)) * Assn.block (pOut + adh.card) (B - adh.card)

theorem tdAdhesion_meets {ws : ℕ} {prog : Program} {f interP : ℕ}
    {Tinter : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdAdhesion interP))
    (hinter : Meets ws prog interP ((tdSortedInterSpec ws).withCost fun (as, bs, _) _ => Tinter as.length bs.length))
    (hinter_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tinter a1 b1 ≤ Tinter a2 b2) :
    Meets ws prog f ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tinter B B + 60) := by
  sep_enter ⟨cap, B, x, parList, blList, bagFlat, bx, bp⟩ with hx hplen hbllen hbaglen hpar_le hpar_data hws
  sep_words
  have hpPar_x : pPar + x < 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hx_get : parList[x]'(by wr_omega) = parList.getD x cap := by
    simp [List.getD, show x < parList.length by wr_omega]
  sep_step -- par := mem[pPar + x]
  sep_step -- if par == cap
  · have hpar_eq : parList.getD x cap = cap := by rw [← hx_get]; exact hcond
    have hsort0 : ((if parList.getD x cap = cap then (∅ : Finset ℕ) else bx ∩ bp).sort (· ≤ ·)) = [] := by
      simp only [hpar_eq, ↓reduceIte, Finset.sort_empty]
    have hcard0 : (if parList.getD x cap = cap then (∅ : Finset ℕ) else bx ∩ bp).card = 0 := by
      simp only [hpar_eq, ↓reduceIte, Finset.card_empty]
    sep_apply (show Assn.block pOut B =
      Assn.list pOut ((if parList.getD x cap = cap then (∅ : Finset ℕ) else bx ∩ bp).sort (· ≤ ·)) *
      Assn.block (pOut + (if parList.getD x cap = cap then (∅ : Finset ℕ) else bx ∩ bp).card)
        (B - (if parList.getD x cap = cap then (∅ : Finset ℕ) else bx ∩ bp).card) from by
      rw [hsort0, hcard0]; simp)
    sep_step -- return 0
  · wr_set par := parList.getD x cap with hpar_def
    have hpar_eq_get : parList[x]'(by wr_omega) = par := hx_get
    have hpar_lt : par < cap := by wr_omega
    obtain ⟨hne_px, hbl_x, hbx_B, hrow_x, hbl_p, hbp_B, hrow_p⟩ := hpar_data hpar_lt
    have hpBL_x : pBagLen + x < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpBL_p : pBagLen + par < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hxB_le : x * B ≤ cap * B := Nat.mul_le_mul_right B (le_of_lt hx)
    have hparB_le : par * B ≤ cap * B := Nat.mul_le_mul_right B (le_of_lt hpar_lt)
    have hbag_end : bagFlat ≠ [] → pBag + cap * B ≤ 2 ^ ws := fun hne => by
      have := hwords_3 hne; wr_omega
    have hpx_ws : pBag + x * B < 2 ^ ws := by
      by_cases hB0 : B = 0
      · subst hB0; simp; exact hwords_6
      · have hne : bagFlat ≠ [] := List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have hxB_lt : x * B < cap * B := Nat.mul_lt_mul_of_pos_right hx (by wr_omega)
        have := hbag_end hne; wr_omega
    have hpp_ws : pBag + par * B < 2 ^ ws := by
      by_cases hB0 : B = 0
      · subst hB0; simp; exact hwords_6
      · have hne : bagFlat ≠ [] := List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have hparB_lt : par * B < cap * B := Nat.mul_lt_mul_of_pos_right hpar_lt (by wr_omega)
        have := hbag_end hne; wr_omega
    have hpp_ws' : pBag + parList[x]'(by wr_omega) * B < 2 ^ ws := by rw [hpar_eq_get]; exact hpp_ws
    have hparB_ws : parList[x]'(by wr_omega) * B < 2 ^ ws := by rw [hpar_eq_get]; wr_omega
    have hbl_x' : blList[x]'(by wr_omega) = bx.card := by
      simpa [List.getD, show x < blList.length by wr_omega] using hbl_x
    have hbl_p' : blList[par]'(by wr_omega) = bp.card := by
      simpa [List.getD, show par < blList.length by wr_omega] using hbl_p
    sep_step -- lx := mem[pBagLen + x]
    sep_step -- lp := mem[pBagLen + par]
    have hblx_len : blList[x]'(by wr_omega) = (bx.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]; exact hbl_x'
    have hlp_len : lp = (bp.sort (· ≤ ·)).length := by
      rw [hlp, Finset.length_sort, ← hbl_p']; simp [hpar_eq_get]
    sep_step -- px := pBag + x * B
    try subst px
    sep_step -- pp := pBag + par * B
    have hpp_addr : pBag + par * B = pp := by rw [← hpar_eq_get]; exact hpp.symm
    obtain ⟨Fbag, hFbag⟩ := exists_frame_flat_two_rows pBag hbaglen hx hpar_lt (Ne.symm hne_px)
    sep_apply hFbag
    sep_apply (show Assn.list (pBag + x * B) (flatRow bagFlat B x) =
      Assn.list (pBag + x * B) (bx.sort (· ≤ ·)) *
      Assn.list (pBag + x * B + bx.card) (List.replicate (B - bx.card) 0) from by
      rw [hrow_x, assn_encodeBagRow_split])
    sep_apply (show Assn.list (pBag + par * B) (flatRow bagFlat B par) =
      Assn.list pp (bp.sort (· ≤ ·)) *
      Assn.list (pBag + par * B + bp.card) (List.replicate (B - bp.card) 0) from by
      rw [hrow_p, assn_encodeBagRow_split, hpp_addr])
    have hbx_len : (bx.sort (· ≤ ·)).length ≤ B := by rw [Finset.length_sort]; exact hbx_B
    have hws_inter : B + (bp.sort (· ≤ ·)).length + 16 < 2 ^ ws := by rw [Finset.length_sort]; wr_omega
    sep_step from (bx.sort (· ≤ ·), bp.sort (· ≤ ·), B)
    -- Re-pack `bagFlat`
    sep_apply (show Assn.list (pBag + x * B) (bx.sort (· ≤ ·)) *
        Assn.list (pBag + x * B + bx.card) (List.replicate (B - bx.card) 0) =
      Assn.list (pBag + x * B) (flatRow bagFlat B x) from by
      rw [hrow_x, assn_encodeBagRow_split])
    sep_apply (show Assn.list pp (bp.sort (· ≤ ·)) *
        Assn.list (pBag + par * B + bp.card) (List.replicate (B - bp.card) 0) =
      Assn.list (pBag + par * B) (flatRow bagFlat B par) from by
      rw [hrow_p, assn_encodeBagRow_split, hpp_addr])
    sep_apply hFbag.symm
    have hpar_ne : par ≠ cap := by wr_omega
    have hres_eq : sortedInter (bx.sort (· ≤ ·)) (bp.sort (· ≤ ·)) =
        (if par = cap then (∅ : Finset ℕ) else bx ∩ bp).sort (· ≤ ·) := by
      simp only [hpar_ne, ↓reduceIte]; exact sortedInter_eq_finset_inter bx bp
    have hres_len : (sortedInter (bx.sort (· ≤ ·)) (bp.sort (· ≤ ·))).length =
        (if par = cap then (∅ : Finset ℕ) else bx ∩ bp).card := by
      rw [hres_eq, Finset.length_sort]
    sep_apply (show Assn.list pOut (sortedInter (bx.sort (· ≤ ·)) (bp.sort (· ≤ ·))) =
      Assn.list pOut ((if par = cap then (∅ : Finset ℕ) else bx ∩ bp).sort (· ≤ ·)) from
      congrArg _ hres_eq)
    sep_apply (show Assn.block (pOut + (sortedInter (bx.sort (· ≤ ·)) (bp.sort (· ≤ ·))).length)
        (B - (sortedInter (bx.sort (· ≤ ·)) (bp.sort (· ≤ ·))).length) =
      Assn.block (pOut + (if par = cap then (∅ : Finset ℕ) else bx ∩ bp).card)
        (B - (if par = cap then (∅ : Finset ℕ) else bx ∩ bp).card) from by rw [hres_len])
    have hTle : (Tinter (bx.sort (· ≤ ·)).length (bp.sort (· ≤ ·)).length : ℤ) ≤ Tinter B B :=
      Nat.cast_le.mpr (hinter_mono _ _ _ _ (by rw [Finset.length_sort]; exact hbx_B)
        (by rw [Finset.length_sort]; exact hbp_B))
    sep_step -- return k

/-! ### 3. `tdGetOrZero` and `tdRecomputeStats`: recompute `height[x]`, `size[x]`, `cmpsize[x]` (`Lemma 3.5` / `Lemma A.1`) -/

/-- Returns `mem[pArr + idx]` if `idx < cap`, else `0` (`O(1)`). -/
wram_def tdGetOrZero (pArr, cap, idx) {
  v := 0
  if idx < cap {
    v := mem[pArr + idx]
  }
  return v
}

def tdGetOrZeroSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, idx) args =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, xs.length, idx] ∧ xs.length + 8 < 2 ^ ws⌝ *
      Assn.list pArr xs
  post := fun (xs, idx) args v =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, xs.length, idx] ∧ v = if idx < xs.length then xs.getD idx 0 else 0⌝ *
      Assn.list pArr xs

theorem tdGetOrZero_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdGetOrZero) :
    Meets ws prog f ((tdGetOrZeroSpec ws).withCost fun _ _ => 30) := by
  sep_enter ⟨xs, idx⟩ with hws
  sep_words
  sep_step -- v := 0
  sep_step -- if idx < cap
  · have hp_i : pArr + idx < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hret : xs[idx]'hcond = if idx < xs.length then xs.getD idx 0 else 0 := by simp [List.getD, hcond]
    sep_step -- v := mem[pArr + idx]
    sep_step -- return v
  · have hret : (0 : ℕ) = if idx < xs.length then xs.getD idx 0 else 0 := by simp [show ¬ idx < xs.length by wr_omega]
    sep_step -- skip
    sep_step -- return 0

/-- Writes `lc + rc + (lx - kAdh)` to `mem[pCmp + x]` (`O(1)`). -/
wram_def tdWriteCmp (pCmp, x, lc, rc, lx, kAdh) {
  mem[pCmp + x] := lc + rc + (lx - kAdh)
  return 0
}

def tdWriteCmpSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cList, x, lc, rc, lx, kAdh) args =>
    ⨆ (pCmp : ℕ),
      ⌜args = [pCmp, x, lc, rc, lx, kAdh] ∧
        x < cList.length ∧ lc + rc + lx < 2 ^ ws ∧ 1 < 2 ^ ws⌝ *
      Assn.list pCmp cList
  post := fun (cList, x, lc, rc, lx, kAdh) args r =>
    ⨆ (pCmp : ℕ),
      ⌜args = [pCmp, x, lc, rc, lx, kAdh] ∧ r = 0⌝ *
      Assn.list pCmp (cList.set x (lc + rc + (lx - kAdh)))

theorem tdWriteCmp_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdWriteCmp) :
    Meets ws prog f ((tdWriteCmpSpec ws).withCost fun _ _ => 20) := by
  sep_enter ⟨cList, x, lc, rc, lx, kAdh⟩ with hx hws h1
  sep_words
  have hpx : pCmp + x < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have h1ws : lc + rc < 2 ^ ws := by wr_omega
  have h2ws : lc + rc + (lx - kAdh) < 2 ^ ws := by wr_omega
  sep_step -- mem[pCmp + x] := ...
  sep_step -- return 0

/-- Recomputes `height[x]`, `size[x]`, `cmpsize[x]` from `left[x]` and `right[x]` and writes
`adhesion(x).sort (· ≤ ·)` to `pAdh`, returning `|adhesion(x)|` (`O(B + 1)`, `[Dyn2023, Lem 3.5 & Lem A.1]`). -/
wram_def tdRecomputeStats (getP adhP wcmpP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pHeight, pSize, pCmp, cap, B, x, pAdh) {
  l := mem[pLeft + x]
  r := mem[pRight + x]
  lh := getP(pHeight, cap, l)
  ls := getP(pSize, cap, l)
  lc := getP(pCmp, cap, l)
  rh := getP(pHeight, cap, r)
  rs := getP(pSize, cap, r)
  rc := getP(pCmp, cap, r)
  mh := lh
  if mh < rh {
    mh := rh
  }
  mem[pHeight + x] := 1 + mh
  mem[pSize + x] := 1 + ls + rs
  kAdh := adhP(pPar, pBagLen, pBag, cap, B, x, pAdh)
  lx := mem[pBagLen + x]
  _w := wcmpP(pCmp, x, lc, rc, lx, kAdh)
  return kAdh
}

/-- Input bundle for `tdRecomputeStatsSpec`. -/
structure TdStatsIn where
  cap : ℕ
  B : ℕ
  x : ℕ
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  hList : List ℕ
  sList : List ℕ
  cList : List ℕ
  bx : Finset ℕ
  bp : Finset ℕ

def tdRecomputeStatsSpec (ws : ℕ) : Spec TdStatsIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pAdh : ℕ),
      let l := d.leftList.getD d.x d.cap
      let r := d.rightList.getD d.x d.cap
      let lh := if l < d.cap then d.hList.getD l 0 else 0
      let rh := if r < d.cap then d.hList.getD r 0 else 0
      let ls := if l < d.cap then d.sList.getD l 0 else 0
      let rs := if r < d.cap then d.sList.getD r 0 else 0
      let lc := if l < d.cap then d.cList.getD l 0 else 0
      let rc := if r < d.cap then d.cList.getD r 0 else 0
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pHeight, pSize, pCmp, d.cap, d.B, d.x, pAdh] ∧
        d.x < d.cap ∧
        d.parList.length = d.cap ∧ d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.hList.length = d.cap ∧ d.sList.length = d.cap ∧ d.cList.length = d.cap ∧
        d.parList.getD d.x d.cap ≤ d.cap ∧
        d.blList.getD d.x 0 = d.bx.card ∧ d.bx.card ≤ d.B ∧
        (d.parList.getD d.x d.cap < d.cap →
          d.parList.getD d.x d.cap ≠ d.x ∧
          flatRow d.bagFlat d.B d.x = encodeBagRow d.B d.bx ∧
          d.blList.getD (d.parList.getD d.x d.cap) 0 = d.bp.card ∧ d.bp.card ≤ d.B ∧
          flatRow d.bagFlat d.B (d.parList.getD d.x d.cap) = encodeBagRow d.B d.bp) ∧
        1 + max lh rh < 2 ^ ws ∧ 1 + ls + rs < 2 ^ ws ∧ lc + rc + d.B < 2 ^ ws ∧
        d.cap + d.cap * d.B + 2 * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pHeight d.hList * Assn.list pSize d.sList * Assn.list pCmp d.cList *
      Assn.block pAdh d.B
  post := fun d args kAdh =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pAdh : ℕ),
      let l := d.leftList.getD d.x d.cap
      let r := d.rightList.getD d.x d.cap
      let lh := if l < d.cap then d.hList.getD l 0 else 0
      let rh := if r < d.cap then d.hList.getD r 0 else 0
      let ls := if l < d.cap then d.sList.getD l 0 else 0
      let rs := if r < d.cap then d.sList.getD r 0 else 0
      let lc := if l < d.cap then d.cList.getD l 0 else 0
      let rc := if r < d.cap then d.cList.getD r 0 else 0
      let adh : Finset ℕ := if d.parList.getD d.x d.cap = d.cap then ∅ else d.bx ∩ d.bp
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pHeight, pSize, pCmp, d.cap, d.B, d.x, pAdh] ∧
        kAdh = adh.card⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pHeight (d.hList.set d.x (1 + max lh rh)) *
      Assn.list pSize (d.sList.set d.x (1 + ls + rs)) *
      Assn.list pCmp (d.cList.set d.x (lc + rc + (d.bx.card - adh.card))) *
      Assn.list pAdh (adh.sort (· ≤ ·)) * Assn.block (pAdh + adh.card) (d.B - adh.card)

theorem tdRecomputeStats_meets {ws : ℕ} {prog : Program} {f getP adhP wcmpP : ℕ}
    {Tget Twcmp : ℕ} {Tadh : ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdRecomputeStats getP adhP wcmpP))
    (hget : Meets ws prog getP ((tdGetOrZeroSpec ws).withCost fun _ _ => Tget))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hwcmp : Meets ws prog wcmpP ((tdWriteCmpSpec ws).withCost fun _ _ => Twcmp)) :
    Meets ws prog f ((tdRecomputeStatsSpec ws).withCost fun d _ => 6 * Tget + Tadh d.B + Twcmp + 130) := by
  sep_enter d with hx hplen hllen hrlen hbllen hbaglen hhlen hslen hclen hpar_le hblx hbxB hpar_data hws_h hws_s hws_c hws
  sep_words
  wr_set l := d.leftList.getD d.x d.cap
  wr_set r := d.rightList.getD d.x d.cap
  have hl_get : d.leftList[d.x]'(by wr_omega) = l := by
    simp [l, show d.x < d.leftList.length by wr_omega]
  have hr_get : d.rightList[d.x]'(by wr_omega) = r := by
    simp [r, show d.x < d.rightList.length by wr_omega]
  have hpL_x : pLeft + d.x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_x : pRight + d.x < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_x : pBagLen + d.x < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpH_x : pHeight + d.x < 2 ^ ws := by have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpS_x : pSize + d.x < 2 ^ ws := by have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_x : pCmp + d.x < 2 ^ ws := by have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hbl_x' : d.blList[d.x]'(by wr_omega) = d.bx.card := by
    simpa [List.getD, show d.x < d.blList.length by wr_omega] using hblx
  have hcap_ws : d.cap + 8 < 2 ^ ws := by wr_omega
  have hpar_data' : d.parList.getD d.x d.cap < d.cap →
      d.parList.getD d.x d.cap ≠ d.x ∧
      d.blList.getD d.x 0 = d.bx.card ∧ d.bx.card ≤ d.B ∧
      flatRow d.bagFlat d.B d.x = encodeBagRow d.B d.bx ∧
      d.blList.getD (d.parList.getD d.x d.cap) 0 = d.bp.card ∧ d.bp.card ≤ d.B ∧
      flatRow d.bagFlat d.B (d.parList.getD d.x d.cap) = encodeBagRow d.B d.bp := fun h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpar_data h
    exact ⟨h1, hblx, hbxB, h2, h3, h4, h5⟩
  wr_set lh := if l < d.cap then d.hList.getD l 0 else 0
  wr_set rh := if r < d.cap then d.hList.getD r 0 else 0
  wr_set ls := if l < d.cap then d.sList.getD l 0 else 0
  wr_set rs := if r < d.cap then d.sList.getD r 0 else 0
  wr_set lc := if l < d.cap then d.cList.getD l 0 else 0
  wr_set rc := if r < d.cap then d.cList.getD r 0 else 0
  have hlh_eq : (if l < d.hList.length then d.hList.getD l 0 else 0) = lh := by simp only [lh, hhlen]
  have hls_eq : (if l < d.sList.length then d.sList.getD l 0 else 0) = ls := by simp only [ls, hslen]
  have hlc_eq : (if l < d.cList.length then d.cList.getD l 0 else 0) = lc := by simp only [lc, hclen]
  have hrh_eq : (if r < d.hList.length then d.hList.getD r 0 else 0) = rh := by simp only [rh, hhlen]
  have hrs_eq : (if r < d.sList.length then d.sList.getD r 0 else 0) = rs := by simp only [rs, hslen]
  have hrc_eq : (if r < d.cList.length then d.cList.getD r 0 else 0) = rc := by simp only [rc, hclen]
  sep_step -- l := mem[pLeft + x]
  sep_step -- r := mem[pRight + x]
  sep_step from (d.hList, l)
  sep_step from (d.sList, l)
  sep_step from (d.cList, l)
  sep_step from (d.hList, r)
  sep_step from (d.sList, r)
  sep_step from (d.cList, r)
  sep_step -- mh := lh
  have h1ls_ws : 1 + ls < 2 ^ ws := by wr_omega
  have hlcrc_ws : lc + rc + d.bx.card < 2 ^ ws := by wr_omega
  sep_step -- if mh < rh
  · have hmax : max lh rh = rh := by wr_omega
    have h1rh_ws : 1 + rh < 2 ^ ws := by wr_omega
    sep_step -- mh := rh
    sep_step -- mem[pHeight + x] := 1 + mh
    sep_step -- mem[pSize + x] := 1 + ls + rs
    sep_step from (d.cap, d.B, d.x, d.parList, d.blList, d.bagFlat, d.bx, d.bp)
    sep_step -- lx := mem[pBagLen + x]
    sep_step from (d.cList, d.x, lc, rc, d.bx.card,
      (if d.parList.getD d.x d.cap = d.cap then (∅ : Finset ℕ) else d.bx ∩ d.bp).card)
    sep_apply (show Assn.list pHeight (d.hList.set d.x (1 + (if r < d.hList.length then d.hList.getD r 0 else 0))) =
      Assn.list pHeight (d.hList.set d.x (1 + max lh rh)) from by rw [hrh_eq, hmax])
    sep_apply (show Assn.list pSize (d.sList.set d.x (1 + (if l < d.sList.length then d.sList.getD l 0 else 0) +
        (if r < d.sList.length then d.sList.getD r 0 else 0))) =
      Assn.list pSize (d.sList.set d.x (1 + ls + rs)) from by rw [hls_eq, hrs_eq])
    sep_step -- return kAdh
  · have hmax : max lh rh = lh := by wr_omega
    have h1lh_ws : 1 + lh < 2 ^ ws := by wr_omega
    sep_step -- skip
    sep_step -- mem[pHeight + x] := 1 + mh
    sep_step -- mem[pSize + x] := 1 + ls + rs
    sep_step from (d.cap, d.B, d.x, d.parList, d.blList, d.bagFlat, d.bx, d.bp)
    sep_step -- lx := mem[pBagLen + x]
    sep_step from (d.cList, d.x, lc, rc, d.bx.card,
      (if d.parList.getD d.x d.cap = d.cap then (∅ : Finset ℕ) else d.bx ∩ d.bp).card)
    sep_apply (show Assn.list pHeight (d.hList.set d.x (1 + (if l < d.hList.length then d.hList.getD l 0 else 0))) =
      Assn.list pHeight (d.hList.set d.x (1 + max lh rh)) from by rw [hlh_eq, hmax])
    sep_apply (show Assn.list pSize (d.sList.set d.x (1 + (if l < d.sList.length then d.sList.getD l 0 else 0) +
        (if r < d.sList.length then d.sList.getD r 0 else 0))) =
      Assn.list pSize (d.sList.set d.x (1 + ls + rs)) from by rw [hls_eq, hrs_eq])
    sep_step -- return kAdh

/-! ### 4. Generic Automaton Evaluator Interface `TDAutEvalSpec` and `tdRecomputeNode` -/

/-- Canonical `BoundariedGraph` built from a `FinGraph` `HB` and boundary `X` (filtering out any
edges with both endpoints in `X` so `no_bnd_edges` holds unconditionally). -/
def leafBG (HB : FinGraph) (X : Finset ℕ) : BoundariedGraph where
  G := {
    Adj := fun u v => HB.toSimpleGraph.Adj u v ∧ ¬ (u ∈ X ∧ v ∈ X)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => h1.ne rfl⟩
  }
  verts := HB.verts
  bnd := X ∩ HB.verts
  bnd_sub := Finset.inter_subset_right
  no_bnd_edges := fun _ hu _ hv ⟨_, hno⟩ =>
    hno ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1⟩

/-- For any leaf `l` of a valid `BoundariedTD`, `leafBG (bagFinGraph (bag l) (edges l)) (bAdhesion l)`
is definitionally equal to `BT.inducedBG hBT l`. -/
lemma leafBG_eq_inducedBG {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    {l : V} (hleaf : BT.tree.children l = ∅) :
    leafBG (bagFinGraph (BT.bag l) (BT.edges l)) (BT.bAdhesion l) = BT.inducedBG hBT l := by
  have hsub_l : BT.tree.subtree l = {l} := by
    rw [BT.tree.subtree_eq_insert_biUnion_children, hleaf]; simp
  have hverts_eq : (BT.inducedBG hBT l).verts = BT.bag l := by
    change BT.bags (BT.tree.subtree l) = BT.bag l
    rw [hsub_l]; simp [RootedTD.bags]
  have hbnd_eq : BT.bAdhesion l ∩ BT.bag l = BT.bAdhesion l :=
    Finset.inter_eq_left.mpr (BT.bAdhesion_subset_bag hBT l)
  have hG_eq : (leafBG (bagFinGraph (BT.bag l) (BT.edges l)) (BT.bAdhesion l)).G =
      (BT.inducedBG hBT l).G := by
    ext u v
    constructor
    · rintro ⟨⟨hne, _, _, he⟩, _⟩
      have he' : s(u, v) ∈ BT.edges l := (Finset.mem_filter.mp he).1
      exact ⟨hne, l, BT.tree.self_mem_subtree l, he'⟩
    · rintro ⟨hne, y, hy, he⟩
      have hyl : y = l := by rw [hsub_l] at hy; exact Finset.mem_singleton.mp hy
      subst y
      have hno : ¬ (u ∈ BT.bAdhesion l ∧ v ∈ BT.bAdhesion l) := by
        rintro ⟨hu, hv⟩
        exact (BT.inducedBG hBT l).no_bnd_edges u hu v hv ⟨hne, l, BT.tree.self_mem_subtree l, he⟩
      obtain ⟨_, hAe⟩ := hBT.1
      obtain ⟨a, ha, b, hb, ha', hb', hadj, hsym, htop⟩ := (hAe l s(u, v)).mp he
      have hspec := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha' hb' hadj
      rw [htop] at hspec
      have huv_bag : u ∈ BT.bag l ∧ v ∈ BT.bag l := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hspec.1.1, hspec.1.2⟩
        · exact ⟨hspec.1.2, hspec.1.1⟩
      refine ⟨⟨hne, huv_bag.1, huv_bag.2, Finset.mem_filter.mpr ⟨he, ?_, ?_⟩⟩, hno⟩
      · simpa [Sym2.mk_isDiag_iff] using hne
      · intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> [exact huv_bag.1; exact huv_bag.2]
  rcases h1 : leafBG (bagFinGraph (BT.bag l) (BT.edges l)) (BT.bAdhesion l) with ⟨G1, v1, b1, _, _⟩
  rcases h2 : BT.inducedBG hBT l with ⟨G2, v2, b2, _, _⟩
  have hG' : G1 = G2 := by rw [h1, h2] at hG_eq; exact hG_eq
  have hv' : v1 = v2 := by
    have : (leafBG (bagFinGraph (BT.bag l) (BT.edges l)) (BT.bAdhesion l)).verts =
        (BT.inducedBG hBT l).verts := hverts_eq.symm
    rw [h1, h2] at this; exact this
  have hb' : b1 = b2 := by
    have : (leafBG (bagFinGraph (BT.bag l) (BT.edges l)) (BT.bAdhesion l)).bnd =
        (BT.inducedBG hBT l).bnd := hbnd_eq
    rw [h1, h2] at this; exact this
  subst hG'; subst hv'; subst hb'; rfl

/-- Input bundle for a generic deterministic tree-decomposition automaton transition evaluator
`evalP(arity, pBagX, lenBagX, pEdgesX, pAdhX, kAdhX, pAdhY, kAdhY, pAdhZ, kAdhZ, pStateY, pStateZ, pStateOut, pCtx, pScr)`. -/
structure TDAutEvalIn (Q : Type*) where
  ell : ℕ
  S : ℕ
  scrWords : ℕ
  arity : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y_adh : Finset ℕ
  Z_adh : Finset ℕ
  qy : Q
  qz : Q
  sy : List ℕ
  sz : List ℕ
  ctx : List ℕ

/-- Next automaton state computed by `A` on `d : TDAutEvalIn Q`. -/
def tdAutEvalResult {Q : Type*} (A : ∀ ell : ℕ, DetTDAutomaton ell Q) (d : TDAutEvalIn Q) : Q :=
  if d.arity = 0 then (A d.ell).init (leafBG d.HB d.X)
  else if d.arity = 1 then (A d.ell).trans d.HB.verts d.X d.Y_adh ∅ d.HB.edges d.qy none
  else (A d.ell).trans d.HB.verts d.X d.Y_adh d.Z_adh d.HB.edges d.qy (some d.qz)

/-- Generic specification for any verified deterministic Word-RAM evaluator of a symmetric
`DetTDAutomaton ell Q` (instantiated by `clEval` for `closureAutomaton` and by `witEval` for the
witness automaton). -/
def tdAutEvalSpec {Q : Type*} (_ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop) : Spec (TDAutEvalIn Q) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pStateY : ℕ) (pStateZ : ℕ) (pStateOut : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := d.ell + 1
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX,
          pAdhX, d.X.card, pAdhY, d.Y_adh.card, pAdhZ, d.Z_adh.card,
          pStateY, pStateZ, pStateOut, pCtx, pScr] ∧
        d.arity ≤ 2 ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧
        d.X ⊆ d.HB.verts ∧ d.Y_adh ⊆ d.HB.verts ∧ d.Z_adh ⊆ d.HB.verts ∧
        (d.arity ≥ 1 → d.sy.length = d.S ∧ StateRep d.ell d.Y_adh d.qy d.sy) ∧
        (d.arity = 2 → d.sz.length = d.S ∧ StateRep d.ell d.Z_adh d.qz d.sz) ∧
        CtxOk d.ell d.ctx ∧ ExtraPre d⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y_adh.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z_adh.sort (· ≤ ·)) *
      (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) *
      (if d.arity = 2 then Assn.list pStateZ d.sz else 1) *
      Assn.block pStateOut d.S *
      Assn.list pCtx d.ctx *
      Assn.block pScr d.scrWords
  post := fun d args _ =>
    ⨆ (pBagX : ℕ) (pEdgesX : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pStateY : ℕ) (pStateZ : ℕ) (pStateOut : ℕ) (pCtx : ℕ) (pScr : ℕ) (sOut : List ℕ),
      let B := d.ell + 1
      ⌜args = [d.arity, pBagX, d.HB.verts.card, pEdgesX,
          pAdhX, d.X.card, pAdhY, d.Y_adh.card, pAdhZ, d.Z_adh.card,
          pStateY, pStateZ, pStateOut, pCtx, pScr] ∧
        sOut.length = d.S ∧ StateRep d.ell d.X (tdAutEvalResult A d) sOut⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdgesX (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y_adh.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z_adh.sort (· ≤ ·)) *
      (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) *
      (if d.arity = 2 then Assn.list pStateZ d.sz else 1) *
      Assn.list pStateOut sOut *
      Assn.list pCtx d.ctx *
      Assn.block pScr d.scrWords

/-- Leaf-node automaton evaluation helper (0 branches, `O(T_eval + 1)`). -/
wram_def tdEvalLeaf (evalP : ℕ)
    (pBagLen, pBag, pEdges, pState, cap, ell, S, x, pAdhX, kAdhX, pCtx, pRest) {
  B := ell + 1
  pAdhY := pRest
  pAdhZ := pRest + B
  pEvalScr := pRest + 2 * B
  lx := mem[pBagLen + x]
  pBagX := pBag + x * B
  pEdgesX := pEdges + x * (B * B)
  pStateOut := pState + x * S
  _r := evalP(0, pBagX, lx, pEdgesX, pAdhX, kAdhX, pAdhY, 0, pAdhZ, 0,
              pState, pState, pStateOut, pCtx, pEvalScr)
  return 0
}

/-- Unary-node automaton evaluation helper (0 branches, `O(T_eval + B + 1)`). -/
wram_def tdEvalUnary (adhP evalP : ℕ)
    (pPar, pBagLen, pBag, pEdges, pState, cap, ell, S, x, y, pAdhX, kAdhX, pCtx, pRest) {
  B := ell + 1
  pAdhY := pRest
  pAdhZ := pRest + B
  pEvalScr := pRest + 2 * B
  kAdhY := adhP(pPar, pBagLen, pBag, cap, B, y, pAdhY)
  pStateY := pState + y * S
  lx := mem[pBagLen + x]
  pBagX := pBag + x * B
  pEdgesX := pEdges + x * (B * B)
  pStateOut := pState + x * S
  _r := evalP(1, pBagX, lx, pEdgesX, pAdhX, kAdhX, pAdhY, kAdhY, pAdhZ, 0,
              pStateY, pState, pStateOut, pCtx, pEvalScr)
  return 0
}

/-- Binary-node automaton evaluation helper (0 branches, `O(T_eval + B + 1)`). -/
wram_def tdEvalBinary (adhP evalP : ℕ)
    (pPar, pBagLen, pBag, pEdges, pState, cap, ell, S, x, y, z, pAdhX, kAdhX, pCtx, pRest) {
  B := ell + 1
  pAdhY := pRest
  pAdhZ := pRest + B
  pEvalScr := pRest + 2 * B
  kAdhY := adhP(pPar, pBagLen, pBag, cap, B, y, pAdhY)
  pStateY := pState + y * S
  kAdhZ := adhP(pPar, pBagLen, pBag, cap, B, z, pAdhZ)
  pStateZ := pState + z * S
  lx := mem[pBagLen + x]
  pBagX := pBag + x * B
  pEdgesX := pEdges + x * (B * B)
  pStateOut := pState + x * S
  _r := evalP(2, pBagX, lx, pEdgesX, pAdhX, kAdhX, pAdhY, kAdhY, pAdhZ, kAdhZ,
              pStateY, pStateZ, pStateOut, pCtx, pEvalScr)
  return 0
}

/-- Recomputes `height[x]`, `size[x]`, `cmpsize[x]` and evaluates the attached automaton
transition to update `state[x]` (`O(T_eval + B + 1)`).
Scratch layout at `pScr`: `pAdhX := pScr` (`B`), `pRest := pScr + B` (`2 * B + scrWords`). -/
wram_def tdRecomputeNode (statsP eval0P eval1P eval2P : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
     cap, ell, S, x, pCtx, pScr) {
  B := ell + 1
  pAdhX := pScr
  pRest := pScr + B
  kAdhX := statsP(pPar, pLeft, pRight, pBagLen, pBag, pHeight, pSize, pCmp, cap, B, x, pAdhX)
  l := mem[pLeft + x]
  r := mem[pRight + x]
  if l < cap {
    if r < cap {
      _r := eval2P(pPar, pBagLen, pBag, pEdges, pState, cap, ell, S, x, l, r, pAdhX, kAdhX, pCtx, pRest)
      return 0
    } else {
      _r := eval1P(pPar, pBagLen, pBag, pEdges, pState, cap, ell, S, x, l, pAdhX, kAdhX, pCtx, pRest)
      return 0
    }
  } else {
    if r < cap {
      _r := eval1P(pPar, pBagLen, pBag, pEdges, pState, cap, ell, S, x, r, pAdhX, kAdhX, pCtx, pRest)
      return 0
    } else {
      _r := eval0P(pBagLen, pBag, pEdges, pState, cap, ell, S, x, pAdhX, kAdhX, pCtx, pRest)
      return 0
    }
  }
}

/-- Input bundle for `tdEvalLeafSpec`. -/
structure TdEvalLeafIn (Q : Type*) where
  cap : ℕ
  x : ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  stateFlat : List ℕ
  ev : TDAutEvalIn Q

def tdEvalLeafSpec {Q : Type*} (ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop) : Spec (TdEvalLeafIn Q) where
  pre := fun d args =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pState : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pRest : ℕ),
      let B := d.ev.ell + 1
      ⌜args = [pBagLen, pBag, pEdges, pState, d.cap, d.ev.ell, d.ev.S, d.x, pAdhX, d.ev.X.card, pCtx, pRest] ∧
        d.x < d.cap ∧ d.ev.arity = 0 ∧ d.ev.Y_adh = ∅ ∧ d.ev.Z_adh = ∅ ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * B ∧
        d.edgesFlat.length = d.cap * (B * B) ∧ d.stateFlat.length = d.cap * d.ev.S ∧
        d.ev.HB.IsCanonical ∧ d.ev.HB.verts.card ≤ B ∧ d.ev.X ⊆ d.ev.HB.verts ∧
        d.blList.getD d.x 0 = d.ev.HB.verts.card ∧
        flatRow d.bagFlat B d.x = encodeBagRow B d.ev.HB.verts ∧
        flatRow d.edgesFlat (B * B) d.x = encodeClAdj B d.ev.HB ∧
        CtxOk d.ev.ell d.ev.ctx ∧ ExtraPre d.ev ∧ 1 ≤ d.ev.scrWords ∧
        d.cap + d.cap * (B * B) + d.cap * d.ev.S + 3 * B + d.ev.scrWords + 64 < 2 ^ ws⌝ *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pState d.stateFlat * Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) *
      Assn.list pCtx d.ev.ctx * Assn.block pRest (2 * B + d.ev.scrWords)
  post := fun d args _ =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pState : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pRest : ℕ) (sOut : List ℕ),
      let B := d.ev.ell + 1
      ⌜args = [pBagLen, pBag, pEdges, pState, d.cap, d.ev.ell, d.ev.S, d.x, pAdhX, d.ev.X.card, pCtx, pRest] ∧
        sOut.length = d.ev.S ∧ StateRep d.ev.ell d.ev.X (tdAutEvalResult A d.ev) sOut⌝ *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pState (flatSetRow d.stateFlat d.ev.S d.x sOut) * Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) *
      Assn.list pCtx d.ev.ctx * Assn.block pRest (2 * B + d.ev.scrWords)

private lemma tdEval_rest_split (pRest B scrWords : ℕ) :
    Assn.block pRest (2 * B + scrWords) =
      Assn.block pRest B * Assn.block (pRest + B) B * Assn.block (pRest + 2 * B) scrWords := by
  have h1 : 2 * B + scrWords = B + (B + scrWords) := by wr_omega
  rw [h1, Assn.block_add, Assn.block_add]
  have ha : pRest + B + B = pRest + 2 * B := by wr_omega
  rw [ha]; ac_rfl

theorem tdEvalLeaf_meets {Q : Type*} {ws : ℕ} {prog : Program} {f evalP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {Teval : TDAutEvalIn Q → ℕ}
    (hp : prog.procs[f]? = some (tdEvalLeaf evalP))
    (heval : Meets ws prog evalP ((tdAutEvalSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Teval d)) :
    Meets ws prog f ((tdEvalLeafSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Teval d.ev + 80) := by
  sep_enter d with hx har hY0 hZ0 hbllen hbaglen hedgelen hstatelen hHBcan hHBcard hXsub hblx hbagx hedgex hctx hextra hscr1 hws
  sep_apply (show Assn.block pRest (2 * (d.ev.ell + 1) + d.ev.scrWords) =
    ⨆ initRest : List ℕ, ⌜initRest.length = 2 * (d.ev.ell + 1) + d.ev.scrWords⌝ * Assn.list pRest initRest from rfl)
  sep_words
  wr_set B := d.ev.ell + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cap * B ≤ d.cap * (B * B) := Nat.mul_le_mul_left d.cap hB_le_BB
  have hrest_end : pRest + (2 * B + d.ev.scrWords) ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pRest) h)
  sep_apply (tdEval_rest_split pRest B d.ev.scrWords)
  have hpBL_x : pBagLen + d.x < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hxB_ws : d.x * B < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx hB_pos; wr_omega
  have hBB_ws : B * B < 2 ^ ws := by have : 1 * (B * B) ≤ d.cap * (B * B) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have hxBB_ws : d.x * (B * B) < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hxS_ws : d.x * d.ev.S < 2 ^ ws := by have := Nat.mul_le_mul_right d.ev.S (le_of_lt hx); wr_omega
  have hpBag_x : pBag + d.x * B < 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) hB_pos))
    have : d.x * B < d.cap * B := Nat.mul_lt_mul_of_pos_right hx hB_pos; wr_omega
  have hpEdg_x : pEdges + d.x * (B * B) < 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : d.x * (B * B) < d.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hpSt_x : pState + d.x * d.ev.S < 2 ^ ws := by
    by_cases hS0 : d.ev.S = 0
    · simp [hS0]; exact hwords_11
    · have := hwords_4 (List.ne_nil_of_length_pos (by rw [hstatelen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.x * d.ev.S < d.cap * d.ev.S := Nat.mul_lt_mul_of_pos_right hx (by wr_omega); wr_omega
  have hbl_x' : d.blList[d.x]'(by wr_omega) = d.ev.HB.verts.card := by
    simpa [List.getD, show d.x < d.blList.length by wr_omega] using hblx
  sep_step -- B := ell + 1
  try subst B_1
  sep_step -- pAdhY := pRest
  sep_step -- pAdhZ := pRest + B
  sep_step -- pEvalScr := pRest + 2 * B
  sep_step -- lx := mem[pBagLen + x]
  sep_step -- pBagX := pBag + x * B
  try subst pBagX
  sep_step -- pEdgesX := pEdges + x * (B * B)
  try subst pEdgesX
  sep_step -- pStateOut := pState + x * S
  try subst pStateOut
  sep_apply (assn_flat_split_row pBag hbaglen hx)
  sep_apply (show Assn.list (pBag + d.x * B) (flatRow d.bagFlat B d.x) =
    Assn.list (pBag + d.x * B) (d.ev.HB.verts.sort (· ≤ ·)) *
    Assn.list (pBag + d.x * B + d.ev.HB.verts.card) (List.replicate (B - d.ev.HB.verts.card) 0) from by
    rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pEdges hedgelen hx)
  sep_apply (show Assn.list (pEdges + d.x * (B * B)) (flatRow d.edgesFlat (B * B) d.x) =
    Assn.list (pEdges + d.x * (B * B)) (encodeClAdj B d.ev.HB) from congrArg _ hedgex)
  sep_apply (assn_flat_split_row pState hstatelen hx)
  sep_apply (Assn.list_le_block (a := pState + d.x * d.ev.S) (flatRow_length hstatelen hx))
  sep_apply (show Assn.block pRest B = Assn.list pRest (d.ev.Y_adh.sort (· ≤ ·)) * Assn.block pRest B from by simp [hY0])
  sep_apply (show Assn.block (pRest + B) B = Assn.list (pRest + B) (d.ev.Z_adh.sort (· ≤ ·)) * Assn.block (pRest + B) B from by simp [hZ0])
  sep_apply (show Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) =
    Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) *
    (if d.ev.arity ≥ 1 then Assn.list pState d.ev.sy else 1) *
    (if d.ev.arity = 2 then Assn.list pState d.ev.sz else 1) from by simp [har])
  have hY_sub : d.ev.Y_adh ⊆ d.ev.HB.verts := by simp [hY0]
  have hZ_sub : d.ev.Z_adh ⊆ d.ev.HB.verts := by simp [hZ0]
  have hsy_pre : d.ev.arity ≥ 1 → d.ev.sy.length = d.ev.S ∧ StateRep d.ev.ell d.ev.Y_adh d.ev.qy d.ev.sy := fun h => by wr_omega
  have hsz_pre : d.ev.arity = 2 → d.ev.sz.length = d.ev.S ∧ StateRep d.ev.ell d.ev.Z_adh d.ev.qz d.ev.sz := fun h => by wr_omega
  sep_step from d.ev
  have hsOut_len : sOut.length = d.ev.S := by assumption
  sep_apply (show Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) *
    (if d.ev.arity ≥ 1 then Assn.list pState d.ev.sy else 1) *
    (if d.ev.arity = 2 then Assn.list pState d.ev.sz else 1) =
    Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) from by simp [har])
  sep_apply (show Assn.list (pBag + d.x * B) (d.ev.HB.verts.sort (· ≤ ·)) *
      Assn.list (pBag + d.x * B + d.ev.HB.verts.card) (List.replicate (B - d.ev.HB.verts.card) 0) =
    Assn.list (pBag + d.x * B) (flatRow d.bagFlat B d.x) from by rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pBag hbaglen hx).symm
  sep_apply (show Assn.list (pEdges + d.x * (B * B)) (encodeClAdj B d.ev.HB) =
    Assn.list (pEdges + d.x * (B * B)) (flatRow d.edgesFlat (B * B) d.x) from congrArg _ hedgex.symm)
  sep_apply (assn_flat_split_row pEdges hedgelen hx).symm
  sep_apply (assn_flat_set_row pState hstatelen hsOut_len hx).symm
  sep_apply (show Assn.list pRest (d.ev.Y_adh.sort (· ≤ ·)) * Assn.block pRest B = Assn.block pRest B from by simp [hY0])
  sep_apply (show Assn.list (pRest + B) (d.ev.Z_adh.sort (· ≤ ·)) * Assn.block (pRest + B) B = Assn.block (pRest + B) B from by simp [hZ0])
  sep_apply (tdEval_rest_split pRest B d.ev.scrWords).symm
  sep_step -- return 0

/-- Input bundle for `tdEvalUnarySpec`. -/
structure TdEvalUnaryIn (Q : Type*) where
  cap : ℕ
  x : ℕ
  y : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  stateFlat : List ℕ
  by_ : Finset ℕ
  ev : TDAutEvalIn Q

def tdEvalUnarySpec {Q : Type*} (ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop) : Spec (TdEvalUnaryIn Q) where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pState : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pRest : ℕ),
      let B := d.ev.ell + 1
      ⌜args = [pPar, pBagLen, pBag, pEdges, pState, d.cap, d.ev.ell, d.ev.S, d.x, d.y, pAdhX, d.ev.X.card, pCtx, pRest] ∧
        d.x < d.cap ∧ d.y < d.cap ∧ d.y ≠ d.x ∧ d.parList.getD d.y d.cap = d.x ∧
        d.ev.arity = 1 ∧ d.ev.Y_adh = d.by_ ∩ d.ev.HB.verts ∧ d.ev.Z_adh = ∅ ∧
        d.ev.sy = flatRow d.stateFlat d.ev.S d.y ∧
        d.parList.length = d.cap ∧ d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * B ∧
        d.edgesFlat.length = d.cap * (B * B) ∧ d.stateFlat.length = d.cap * d.ev.S ∧
        d.ev.HB.IsCanonical ∧ d.ev.HB.verts.card ≤ B ∧ d.ev.X ⊆ d.ev.HB.verts ∧
        d.blList.getD d.x 0 = d.ev.HB.verts.card ∧
        flatRow d.bagFlat B d.x = encodeBagRow B d.ev.HB.verts ∧
        flatRow d.edgesFlat (B * B) d.x = encodeClAdj B d.ev.HB ∧
        d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
        flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
        StateRep d.ev.ell d.ev.Y_adh d.ev.qy d.ev.sy ∧
        CtxOk d.ev.ell d.ev.ctx ∧ ExtraPre d.ev ∧ 1 ≤ d.ev.scrWords ∧
        d.cap + d.cap * (B * B) + d.cap * d.ev.S + 3 * B + d.ev.scrWords + 64 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat * Assn.list pState d.stateFlat *
      Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) * Assn.list pCtx d.ev.ctx *
      Assn.block pRest (2 * B + d.ev.scrWords)
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pState : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pRest : ℕ) (sOut : List ℕ),
      let B := d.ev.ell + 1
      ⌜args = [pPar, pBagLen, pBag, pEdges, pState, d.cap, d.ev.ell, d.ev.S, d.x, d.y, pAdhX, d.ev.X.card, pCtx, pRest] ∧
        sOut.length = d.ev.S ∧ StateRep d.ev.ell d.ev.X (tdAutEvalResult A d.ev) sOut⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat * Assn.list pState (flatSetRow d.stateFlat d.ev.S d.x sOut) *
      Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) * Assn.list pCtx d.ev.ctx *
      Assn.block pRest (2 * B + d.ev.scrWords)

theorem tdEvalUnary_meets {Q : Type*} {ws : ℕ} {prog : Program} {f adhP evalP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {Tadh : ℕ → ℕ} {Teval : TDAutEvalIn Q → ℕ}
    (hp : prog.procs[f]? = some (tdEvalUnary adhP evalP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (heval : Meets ws prog evalP ((tdAutEvalSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Teval d)) :
    Meets ws prog f ((tdEvalUnarySpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      Tadh (d.ev.ell + 1) + Teval d.ev + 100) := by
  sep_enter d with hx hy hne hy_par har hYeq hZ0 hsy hplen hbllen hbaglen hedgelen hstatelen
    hHBcan hHBcard hXsub hblx hbagx hedgex hbly hbyB hbagy hsty hctx hextra hscr1 hws
  sep_apply (show Assn.block pRest (2 * (d.ev.ell + 1) + d.ev.scrWords) =
    ⨆ initRest : List ℕ, ⌜initRest.length = 2 * (d.ev.ell + 1) + d.ev.scrWords⌝ * Assn.list pRest initRest from rfl)
  sep_words
  wr_set B := d.ev.ell + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cap * B ≤ d.cap * (B * B) := Nat.mul_le_mul_left d.cap hB_le_BB
  have hrest_end : pRest + (2 * B + d.ev.scrWords) ≤ 2 ^ ws := by
    have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pRest) h)
  sep_apply (tdEval_rest_split pRest B d.ev.scrWords)
  have hpBL_x : pBagLen + d.x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hxB_ws : d.x * B < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx hB_pos; wr_omega
  have hBB_ws : B * B < 2 ^ ws := by have : 1 * (B * B) ≤ d.cap * (B * B) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have hxBB_ws : d.x * (B * B) < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hxS_ws : d.x * d.ev.S < 2 ^ ws := by have := Nat.mul_le_mul_right d.ev.S (le_of_lt hx); wr_omega
  have hyS_ws : d.y * d.ev.S < 2 ^ ws := by have := Nat.mul_le_mul_right d.ev.S (le_of_lt hy); wr_omega
  have hpBag_x : pBag + d.x * B < 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) hB_pos))
    have : d.x * B < d.cap * B := Nat.mul_lt_mul_of_pos_right hx hB_pos; wr_omega
  have hpEdg_x : pEdges + d.x * (B * B) < 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : d.x * (B * B) < d.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hpSt_x : pState + d.x * d.ev.S < 2 ^ ws := by
    by_cases hS0 : d.ev.S = 0
    · simp [hS0]; exact hwords_13
    · have := hwords_5 (List.ne_nil_of_length_pos (by rw [hstatelen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.x * d.ev.S < d.cap * d.ev.S := Nat.mul_lt_mul_of_pos_right hx (by wr_omega); wr_omega
  have hpSt_y : pState + d.y * d.ev.S < 2 ^ ws := by
    by_cases hS0 : d.ev.S = 0
    · simp [hS0]; exact hwords_13
    · have := hwords_5 (List.ne_nil_of_length_pos (by rw [hstatelen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.y * d.ev.S < d.cap * d.ev.S := Nat.mul_lt_mul_of_pos_right hy (by wr_omega); wr_omega
  have hbl_x' : d.blList[d.x]'(by wr_omega) = d.ev.HB.verts.card := by
    simpa [List.getD, show d.x < d.blList.length by wr_omega] using hblx
  have hy_par_le : d.parList.getD d.y d.cap ≤ d.cap := by rw [hy_par]; exact le_of_lt hx
  have hy_par_ne : d.parList.getD d.y d.cap ≠ d.cap := by rw [hy_par]; wr_omega
  have hy_pdat : d.parList.getD d.y d.cap < d.cap →
      d.parList.getD d.y d.cap ≠ d.y ∧ d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
      flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
      d.blList.getD (d.parList.getD d.y d.cap) 0 = d.ev.HB.verts.card ∧ d.ev.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.y d.cap) = encodeBagRow B d.ev.HB.verts := fun _ => by
    rw [hy_par]; exact ⟨Ne.symm hne, hbly, hbyB, hbagy, hblx, hHBcard, hbagx⟩
  sep_step -- B := ell + 1
  try subst B_1
  sep_step -- pAdhY := pRest
  sep_step -- pAdhZ := pRest + B
  sep_step -- pEvalScr := pRest + 2 * B
  sep_step from (d.cap, B, d.y, d.parList, d.blList, d.bagFlat, d.by_, d.ev.HB.verts)
  sep_step -- pStateY := pState + y * S
  try subst pStateY
  sep_step -- lx := mem[pBagLen + x]
  sep_step -- pBagX := pBag + x * B
  try subst pBagX
  sep_step -- pEdgesX := pEdges + x * (B * B)
  try subst pEdgesX
  sep_step -- pStateOut := pState + x * S
  try subst pStateOut
  sep_apply (assn_flat_split_row pBag hbaglen hx)
  sep_apply (show Assn.list (pBag + d.x * B) (flatRow d.bagFlat B d.x) =
    Assn.list (pBag + d.x * B) (d.ev.HB.verts.sort (· ≤ ·)) *
    Assn.list (pBag + d.x * B + d.ev.HB.verts.card) (List.replicate (B - d.ev.HB.verts.card) 0) from by
    rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pEdges hedgelen hx)
  sep_apply (show Assn.list (pEdges + d.x * (B * B)) (flatRow d.edgesFlat (B * B) d.x) =
    Assn.list (pEdges + d.x * (B * B)) (encodeClAdj B d.ev.HB) from congrArg _ hedgex)
  obtain ⟨Fst, hFst_in, hFst_out⟩ := exists_frame_flat_two_rows_rw pState hstatelen hx hy (Ne.symm hne)
  sep_apply hFst_in
  sep_apply (Assn.list_le_block (a := pState + d.x * d.ev.S) (flatRow_length hstatelen hx))
  sep_apply (show Assn.list (pState + d.y * d.ev.S) (flatRow d.stateFlat d.ev.S d.y) =
    (if d.ev.arity ≥ 1 then Assn.list (pState + d.y * d.ev.S) d.ev.sy else 1) from by simp [har, hsy])
  have hY_if : (if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts) = d.ev.Y_adh := by
    simp only [hy_par_ne, ↓reduceIte, hYeq]
  sep_apply (show Assn.list pRest ((if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts).sort (· ≤ ·)) =
    Assn.list pRest (d.ev.Y_adh.sort (· ≤ ·)) from by rw [hY_if])
  sep_apply (show Assn.block (pRest + B) B =
    Assn.list (pRest + B) (d.ev.Z_adh.sort (· ≤ ·)) * Assn.block (pRest + B) B from by simp [hZ0])
  sep_apply (show Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) =
    Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) * (if d.ev.arity = 2 then Assn.list pState d.ev.sz else 1) from by simp [har])
  have hY_sub : d.ev.Y_adh ⊆ d.ev.HB.verts := by rw [hYeq]; exact Finset.inter_subset_right
  have hZ_sub : d.ev.Z_adh ⊆ d.ev.HB.verts := by simp [hZ0]
  have hsy_len : d.ev.sy.length = d.ev.S := by rw [hsy]; exact flatRow_length hstatelen hy
  have hsy_pre : d.ev.arity ≥ 1 → d.ev.sy.length = d.ev.S ∧ StateRep d.ev.ell d.ev.Y_adh d.ev.qy d.ev.sy := fun _ => ⟨hsy_len, hsty⟩
  have hsz_pre : d.ev.arity = 2 → d.ev.sz.length = d.ev.S ∧ StateRep d.ev.ell d.ev.Z_adh d.ev.qz d.ev.sz := fun h => by wr_omega
  have hkAdhY_eq : kAdhY = d.ev.Y_adh.card := by rw [hkAdhY, hY_if]
  sep_step from d.ev
  have hsOut_len : sOut.length = d.ev.S := by assumption
  sep_apply (show Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) * (if d.ev.arity = 2 then Assn.list pState d.ev.sz else 1) =
    Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) from by simp [har])
  sep_apply (show Assn.list (pBag + d.x * B) (d.ev.HB.verts.sort (· ≤ ·)) *
      Assn.list (pBag + d.x * B + d.ev.HB.verts.card) (List.replicate (B - d.ev.HB.verts.card) 0) =
    Assn.list (pBag + d.x * B) (flatRow d.bagFlat B d.x) from by rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pBag hbaglen hx).symm
  sep_apply (show Assn.list (pEdges + d.x * (B * B)) (encodeClAdj B d.ev.HB) =
    Assn.list (pEdges + d.x * (B * B)) (flatRow d.edgesFlat (B * B) d.x) from congrArg _ hedgex.symm)
  sep_apply (assn_flat_split_row pEdges hedgelen hx).symm
  sep_apply (show (if d.ev.arity ≥ 1 then Assn.list (pState + d.y * d.ev.S) d.ev.sy else 1) =
    Assn.list (pState + d.y * d.ev.S) (flatRow d.stateFlat d.ev.S d.y) from by simp [har, hsy])
  sep_apply (hFst_out sOut hsOut_len).symm
  sep_apply (show Assn.block (pRest + (if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts).card)
      (B - (if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts).card) =
    Assn.block (pRest + d.ev.Y_adh.card) (B - d.ev.Y_adh.card) from by rw [hY_if])
  sep_apply (list_block_le_block_pd (p := pRest) (l := d.ev.Y_adh.sort (· ≤ ·))
    (Finset.length_sort _) (le_trans (Finset.card_le_card hY_sub) hHBcard))
  sep_apply (show Assn.list (pRest + B) (d.ev.Z_adh.sort (· ≤ ·)) * Assn.block (pRest + B) B = Assn.block (pRest + B) B from by simp [hZ0])
  sep_apply (tdEval_rest_split pRest B d.ev.scrWords).symm
  sep_step -- return 0

/-- Input bundle for `tdEvalBinarySpec`. -/
structure TdEvalBinaryIn (Q : Type*) where
  cap : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  stateFlat : List ℕ
  by_ : Finset ℕ
  bz_ : Finset ℕ
  ev : TDAutEvalIn Q

def tdEvalBinarySpec {Q : Type*} (ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop) : Spec (TdEvalBinaryIn Q) where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pState : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pRest : ℕ),
      let B := d.ev.ell + 1
      ⌜args = [pPar, pBagLen, pBag, pEdges, pState, d.cap, d.ev.ell, d.ev.S, d.x, d.y, d.z, pAdhX, d.ev.X.card, pCtx, pRest] ∧
        d.x < d.cap ∧ d.y < d.cap ∧ d.z < d.cap ∧ d.y ≠ d.x ∧ d.z ≠ d.x ∧ d.z ≠ d.y ∧
        d.parList.getD d.y d.cap = d.x ∧ d.parList.getD d.z d.cap = d.x ∧
        d.ev.arity = 2 ∧ d.ev.Y_adh = d.by_ ∩ d.ev.HB.verts ∧ d.ev.Z_adh = d.bz_ ∩ d.ev.HB.verts ∧
        d.ev.sy = flatRow d.stateFlat d.ev.S d.y ∧ d.ev.sz = flatRow d.stateFlat d.ev.S d.z ∧
        d.parList.length = d.cap ∧ d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * B ∧
        d.edgesFlat.length = d.cap * (B * B) ∧ d.stateFlat.length = d.cap * d.ev.S ∧
        d.ev.HB.IsCanonical ∧ d.ev.HB.verts.card ≤ B ∧ d.ev.X ⊆ d.ev.HB.verts ∧
        d.blList.getD d.x 0 = d.ev.HB.verts.card ∧
        flatRow d.bagFlat B d.x = encodeBagRow B d.ev.HB.verts ∧
        flatRow d.edgesFlat (B * B) d.x = encodeClAdj B d.ev.HB ∧
        d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
        flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
        d.blList.getD d.z 0 = d.bz_.card ∧ d.bz_.card ≤ B ∧
        flatRow d.bagFlat B d.z = encodeBagRow B d.bz_ ∧
        StateRep d.ev.ell d.ev.Y_adh d.ev.qy d.ev.sy ∧
        StateRep d.ev.ell d.ev.Z_adh d.ev.qz d.ev.sz ∧
        CtxOk d.ev.ell d.ev.ctx ∧ ExtraPre d.ev ∧ 1 ≤ d.ev.scrWords ∧
        d.cap + d.cap * (B * B) + d.cap * d.ev.S + 3 * B + d.ev.scrWords + 64 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat * Assn.list pState d.stateFlat *
      Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) * Assn.list pCtx d.ev.ctx *
      Assn.block pRest (2 * B + d.ev.scrWords)
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pState : ℕ) (pAdhX : ℕ) (pCtx : ℕ) (pRest : ℕ) (sOut : List ℕ),
      let B := d.ev.ell + 1
      ⌜args = [pPar, pBagLen, pBag, pEdges, pState, d.cap, d.ev.ell, d.ev.S, d.x, d.y, d.z, pAdhX, d.ev.X.card, pCtx, pRest] ∧
        sOut.length = d.ev.S ∧ StateRep d.ev.ell d.ev.X (tdAutEvalResult A d.ev) sOut⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat * Assn.list pState (flatSetRow d.stateFlat d.ev.S d.x sOut) *
      Assn.list pAdhX (d.ev.X.sort (· ≤ ·)) * Assn.list pCtx d.ev.ctx *
      Assn.block pRest (2 * B + d.ev.scrWords)

set_option maxHeartbeats 400000 in
theorem tdEvalBinary_meets {Q : Type*} {ws : ℕ} {prog : Program} {f adhP evalP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {Tadh : ℕ → ℕ} {Teval : TDAutEvalIn Q → ℕ}
    (hp : prog.procs[f]? = some (tdEvalBinary adhP evalP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (heval : Meets ws prog evalP ((tdAutEvalSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Teval d)) :
    Meets ws prog f ((tdEvalBinarySpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      2 * Tadh (d.ev.ell + 1) + Teval d.ev + 130) := by
  sep_enter d with hx hy hz hne_y hne_z hne_zy hy_par hz_par har hYeq hZeq hsy hsz hplen hbllen hbaglen hedgelen hstatelen
    hHBcan hHBcard hXsub hblx hbagx hedgex hbly hbyB hbagy hblz hbzB hbagz hsty hstz hctx hextra hscr1 hws
  sep_apply (show Assn.block pRest (2 * (d.ev.ell + 1) + d.ev.scrWords) =
    ⨆ initRest : List ℕ, ⌜initRest.length = 2 * (d.ev.ell + 1) + d.ev.scrWords⌝ * Assn.list pRest initRest from rfl)
  sep_words
  wr_set B := d.ev.ell + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cap * B ≤ d.cap * (B * B) := Nat.mul_le_mul_left d.cap hB_le_BB
  have hrest_end : pRest + (2 * B + d.ev.scrWords) ≤ 2 ^ ws := by
    have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pRest) h)
  sep_apply (tdEval_rest_split pRest B d.ev.scrWords)
  have hpBL_x : pBagLen + d.x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hxB_ws : d.x * B < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx hB_pos; wr_omega
  have hBB_ws : B * B < 2 ^ ws := by have : 1 * (B * B) ≤ d.cap * (B * B) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have hxBB_ws : d.x * (B * B) < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hxS_ws : d.x * d.ev.S < 2 ^ ws := by have := Nat.mul_le_mul_right d.ev.S (le_of_lt hx); wr_omega
  have hyS_ws : d.y * d.ev.S < 2 ^ ws := by have := Nat.mul_le_mul_right d.ev.S (le_of_lt hy); wr_omega
  have hzS_ws : d.z * d.ev.S < 2 ^ ws := by have := Nat.mul_le_mul_right d.ev.S (le_of_lt hz); wr_omega
  have hpBag_x : pBag + d.x * B < 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) hB_pos))
    have : d.x * B < d.cap * B := Nat.mul_lt_mul_of_pos_right hx hB_pos; wr_omega
  have hpEdg_x : pEdges + d.x * (B * B) < 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : d.x * (B * B) < d.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hpSt_x : pState + d.x * d.ev.S < 2 ^ ws := by
    by_cases hS0 : d.ev.S = 0
    · simp [hS0]; exact hwords_13
    · have := hwords_5 (List.ne_nil_of_length_pos (by rw [hstatelen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.x * d.ev.S < d.cap * d.ev.S := Nat.mul_lt_mul_of_pos_right hx (by wr_omega); wr_omega
  have hpSt_y : pState + d.y * d.ev.S < 2 ^ ws := by
    by_cases hS0 : d.ev.S = 0
    · simp [hS0]; exact hwords_13
    · have := hwords_5 (List.ne_nil_of_length_pos (by rw [hstatelen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.y * d.ev.S < d.cap * d.ev.S := Nat.mul_lt_mul_of_pos_right hy (by wr_omega); wr_omega
  have hpSt_z : pState + d.z * d.ev.S < 2 ^ ws := by
    by_cases hS0 : d.ev.S = 0
    · simp [hS0]; exact hwords_13
    · have := hwords_5 (List.ne_nil_of_length_pos (by rw [hstatelen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.z * d.ev.S < d.cap * d.ev.S := Nat.mul_lt_mul_of_pos_right hz (by wr_omega); wr_omega
  have hbl_x' : d.blList[d.x]'(by wr_omega) = d.ev.HB.verts.card := by
    simpa [List.getD, show d.x < d.blList.length by wr_omega] using hblx
  have hy_par_le : d.parList.getD d.y d.cap ≤ d.cap := by rw [hy_par]; exact le_of_lt hx
  have hz_par_le : d.parList.getD d.z d.cap ≤ d.cap := by rw [hz_par]; exact le_of_lt hx
  have hy_par_ne : d.parList.getD d.y d.cap ≠ d.cap := by rw [hy_par]; wr_omega
  have hz_par_ne : d.parList.getD d.z d.cap ≠ d.cap := by rw [hz_par]; wr_omega
  have hy_pdat : d.parList.getD d.y d.cap < d.cap →
      d.parList.getD d.y d.cap ≠ d.y ∧ d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
      flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
      d.blList.getD (d.parList.getD d.y d.cap) 0 = d.ev.HB.verts.card ∧ d.ev.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.y d.cap) = encodeBagRow B d.ev.HB.verts := fun _ => by
    rw [hy_par]; exact ⟨Ne.symm hne_y, hbly, hbyB, hbagy, hblx, hHBcard, hbagx⟩
  have hz_pdat : d.parList.getD d.z d.cap < d.cap →
      d.parList.getD d.z d.cap ≠ d.z ∧ d.blList.getD d.z 0 = d.bz_.card ∧ d.bz_.card ≤ B ∧
      flatRow d.bagFlat B d.z = encodeBagRow B d.bz_ ∧
      d.blList.getD (d.parList.getD d.z d.cap) 0 = d.ev.HB.verts.card ∧ d.ev.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.z d.cap) = encodeBagRow B d.ev.HB.verts := fun _ => by
    rw [hz_par]; exact ⟨Ne.symm hne_z, hblz, hbzB, hbagz, hblx, hHBcard, hbagx⟩
  sep_step -- B := ell + 1
  try subst B_1
  sep_step -- pAdhY := pRest
  sep_step -- pAdhZ := pRest + B
  sep_step -- pEvalScr := pRest + 2 * B
  sep_step from (d.cap, B, d.y, d.parList, d.blList, d.bagFlat, d.by_, d.ev.HB.verts)
  sep_step -- pStateY := pState + y * S
  try subst pStateY
  sep_step from (d.cap, B, d.z, d.parList, d.blList, d.bagFlat, d.bz_, d.ev.HB.verts)
  sep_step -- pStateZ := pState + z * S
  try subst pStateZ
  sep_step -- lx := mem[pBagLen + x]
  sep_step -- pBagX := pBag + x * B
  try subst pBagX
  sep_step -- pEdgesX := pEdges + x * (B * B)
  try subst pEdgesX
  sep_step -- pStateOut := pState + x * S
  try subst pStateOut
  sep_apply (assn_flat_split_row pBag hbaglen hx)
  sep_apply (show Assn.list (pBag + d.x * B) (flatRow d.bagFlat B d.x) =
    Assn.list (pBag + d.x * B) (d.ev.HB.verts.sort (· ≤ ·)) *
    Assn.list (pBag + d.x * B + d.ev.HB.verts.card) (List.replicate (B - d.ev.HB.verts.card) 0) from by
    rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pEdges hedgelen hx)
  sep_apply (show Assn.list (pEdges + d.x * (B * B)) (flatRow d.edgesFlat (B * B) d.x) =
    Assn.list (pEdges + d.x * (B * B)) (encodeClAdj B d.ev.HB) from congrArg _ hedgex)
  obtain ⟨Fst, hFst_in, hFst_out⟩ := exists_frame_flat_three_rows pState hstatelen hx hy hz
    (Ne.symm hne_y) (Ne.symm hne_z) (Ne.symm hne_zy)
  sep_apply hFst_in
  sep_apply (Assn.list_le_block (a := pState + d.x * d.ev.S) (flatRow_length hstatelen hx))
  sep_apply (show Assn.list (pState + d.y * d.ev.S) (flatRow d.stateFlat d.ev.S d.y) =
    (if d.ev.arity ≥ 1 then Assn.list (pState + d.y * d.ev.S) d.ev.sy else 1) from by simp [har, hsy])
  sep_apply (show Assn.list (pState + d.z * d.ev.S) (flatRow d.stateFlat d.ev.S d.z) =
    (if d.ev.arity = 2 then Assn.list (pState + d.z * d.ev.S) d.ev.sz else 1) from by simp [har, hsz])
  have hY_if : (if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts) = d.ev.Y_adh := by
    simp only [hy_par_ne, ↓reduceIte, hYeq]
  have hZ_if : (if d.parList.getD d.z d.cap = d.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.ev.HB.verts) = d.ev.Z_adh := by
    simp only [hz_par_ne, ↓reduceIte, hZeq]
  sep_apply (show Assn.list pRest ((if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts).sort (· ≤ ·)) =
    Assn.list pRest (d.ev.Y_adh.sort (· ≤ ·)) from by rw [hY_if])
  sep_apply (show Assn.list (pRest + B) ((if d.parList.getD d.z d.cap = d.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.ev.HB.verts).sort (· ≤ ·)) =
    Assn.list (pRest + B) (d.ev.Z_adh.sort (· ≤ ·)) from by rw [hZ_if])
  have hY_sub : d.ev.Y_adh ⊆ d.ev.HB.verts := by rw [hYeq]; exact Finset.inter_subset_right
  have hZ_sub : d.ev.Z_adh ⊆ d.ev.HB.verts := by rw [hZeq]; exact Finset.inter_subset_right
  have hsy_len : d.ev.sy.length = d.ev.S := by rw [hsy]; exact flatRow_length hstatelen hy
  have hsz_len : d.ev.sz.length = d.ev.S := by rw [hsz]; exact flatRow_length hstatelen hz
  have hsy_pre : d.ev.arity ≥ 1 → d.ev.sy.length = d.ev.S ∧ StateRep d.ev.ell d.ev.Y_adh d.ev.qy d.ev.sy := fun _ => ⟨hsy_len, hsty⟩
  have hsz_pre : d.ev.arity = 2 → d.ev.sz.length = d.ev.S ∧ StateRep d.ev.ell d.ev.Z_adh d.ev.qz d.ev.sz := fun _ => ⟨hsz_len, hstz⟩
  have hkAdhY_eq : kAdhY = d.ev.Y_adh.card := by rw [hkAdhY, hY_if]
  have hkAdhZ_eq : kAdhZ = d.ev.Z_adh.card := by rw [hkAdhZ, hZ_if]
  sep_step from d.ev
  have hsOut_len : sOut.length = d.ev.S := by assumption
  sep_apply (show Assn.list (pBag + d.x * B) (d.ev.HB.verts.sort (· ≤ ·)) *
      Assn.list (pBag + d.x * B + d.ev.HB.verts.card) (List.replicate (B - d.ev.HB.verts.card) 0) =
    Assn.list (pBag + d.x * B) (flatRow d.bagFlat B d.x) from by rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pBag hbaglen hx).symm
  sep_apply (show Assn.list (pEdges + d.x * (B * B)) (encodeClAdj B d.ev.HB) =
    Assn.list (pEdges + d.x * (B * B)) (flatRow d.edgesFlat (B * B) d.x) from congrArg _ hedgex.symm)
  sep_apply (assn_flat_split_row pEdges hedgelen hx).symm
  sep_apply (show (if d.ev.arity ≥ 1 then Assn.list (pState + d.y * d.ev.S) d.ev.sy else 1) =
    Assn.list (pState + d.y * d.ev.S) (flatRow d.stateFlat d.ev.S d.y) from by simp [har, hsy])
  sep_apply (show (if d.ev.arity = 2 then Assn.list (pState + d.z * d.ev.S) d.ev.sz else 1) =
    Assn.list (pState + d.z * d.ev.S) (flatRow d.stateFlat d.ev.S d.z) from by simp [har, hsz])
  sep_apply (hFst_out sOut hsOut_len).symm
  sep_apply (show Assn.block (pRest + (if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts).card)
      (B - (if d.parList.getD d.y d.cap = d.cap then (∅ : Finset ℕ) else d.by_ ∩ d.ev.HB.verts).card) =
    Assn.block (pRest + d.ev.Y_adh.card) (B - d.ev.Y_adh.card) from by rw [hY_if])
  sep_apply (list_block_le_block_pd (p := pRest) (l := d.ev.Y_adh.sort (· ≤ ·))
    (Finset.length_sort _) (le_trans (Finset.card_le_card hY_sub) hHBcard))
  sep_apply (show Assn.block (pRest + B + (if d.parList.getD d.z d.cap = d.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.ev.HB.verts).card)
      (B - (if d.parList.getD d.z d.cap = d.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.ev.HB.verts).card) =
    Assn.block (pRest + B + d.ev.Z_adh.card) (B - d.ev.Z_adh.card) from by rw [hZ_if])
  sep_apply (list_block_le_block_pd (p := pRest + B) (l := d.ev.Z_adh.sort (· ≤ ·))
    (Finset.length_sort _) (le_trans (Finset.card_le_card hZ_sub) hHBcard))
  sep_apply (tdEval_rest_split pRest B d.ev.scrWords).symm
  sep_step -- return 0

/-- Input bundle for `tdRecomputeNodeSpec`. -/
structure TdRecomputeNodeIn (Q : Type*) where
  cap : ℕ
  ell : ℕ
  S : ℕ
  scrWords : ℕ
  x : ℕ
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  hList : List ℕ
  sList : List ℕ
  cList : List ℕ
  stateFlat : List ℕ
  HB : FinGraph
  bp : Finset ℕ
  by_ : Finset ℕ
  bz_ : Finset ℕ
  qy : Q
  qz : Q
  ctx : List ℕ

/-- Effective child ordering `(arity, y, z)` matching `tdRecomputeNode`. -/
def tdChildOrder (cap l r : ℕ) : ℕ × ℕ × ℕ :=
  if l < cap then
    if r < cap then (2, l, r) else (1, l, cap)
  else
    if r < cap then (1, r, cap) else (0, cap, cap)

/-- Induced `TDAutEvalIn Q` formed by `tdRecomputeNode` at node `x`. -/
def TdRecomputeNodeIn.toEvalIn {Q : Type*} (d : TdRecomputeNodeIn Q) : TDAutEvalIn Q :=
  let l := d.leftList.getD d.x d.cap
  let r := d.rightList.getD d.x d.cap
  let ord := tdChildOrder d.cap l r
  let arity := ord.1
  let y := ord.2.1
  let z := ord.2.2
  let adhX : Finset ℕ := if d.parList.getD d.x d.cap = d.cap then ∅ else d.HB.verts ∩ d.bp
  let adhY : Finset ℕ := if arity ≥ 1 then d.by_ ∩ d.HB.verts else ∅
  let adhZ : Finset ℕ := if arity = 2 then d.bz_ ∩ d.HB.verts else ∅
  { ell := d.ell, S := d.S, scrWords := d.scrWords, arity := arity,
    HB := d.HB, X := adhX, Y_adh := adhY, Z_adh := adhZ,
    qy := d.qy, qz := d.qz,
    sy := if arity ≥ 1 then flatRow d.stateFlat d.S y else [],
    sz := if arity = 2 then flatRow d.stateFlat d.S z else [],
    ctx := d.ctx }

def tdRecomputeNodeSpec {Q : Type*} (ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop) : Spec (TdRecomputeNodeIn Q) where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pState : ℕ) (pCtx : ℕ) (pScr : ℕ),
      let B := d.ell + 1
      let l := d.leftList.getD d.x d.cap
      let r := d.rightList.getD d.x d.cap
      let ord := tdChildOrder d.cap l r
      let arity := ord.1
      let y := ord.2.1
      let z := ord.2.2
      let lh := if l < d.cap then d.hList.getD l 0 else 0
      let rh := if r < d.cap then d.hList.getD r 0 else 0
      let ls := if l < d.cap then d.sList.getD l 0 else 0
      let rs := if r < d.cap then d.sList.getD r 0 else 0
      let lc := if l < d.cap then d.cList.getD l 0 else 0
      let rc := if r < d.cap then d.cList.getD r 0 else 0
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
          d.cap, d.ell, d.S, d.x, pCtx, pScr] ∧
        d.x < d.cap ∧
        d.parList.length = d.cap ∧ d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * B ∧
        d.edgesFlat.length = d.cap * (B * B) ∧
        d.hList.length = d.cap ∧ d.sList.length = d.cap ∧ d.cList.length = d.cap ∧
        d.stateFlat.length = d.cap * d.S ∧
        d.parList.getD d.x d.cap ≤ d.cap ∧
        d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧
        d.blList.getD d.x 0 = d.HB.verts.card ∧
        flatRow d.bagFlat B d.x = encodeBagRow B d.HB.verts ∧
        flatRow d.edgesFlat (B * B) d.x = encodeClAdj B d.HB ∧
        (d.parList.getD d.x d.cap < d.cap →
          d.parList.getD d.x d.cap ≠ d.x ∧
          d.blList.getD (d.parList.getD d.x d.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
          flatRow d.bagFlat B (d.parList.getD d.x d.cap) = encodeBagRow B d.bp) ∧
        (arity ≥ 1 →
          y < d.cap ∧ y ≠ d.x ∧ d.parList.getD y d.cap = d.x ∧
          d.blList.getD y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
          flatRow d.bagFlat B y = encodeBagRow B d.by_ ∧
          StateRep d.ell (d.by_ ∩ d.HB.verts) d.qy (flatRow d.stateFlat d.S y)) ∧
        (arity = 2 →
          z < d.cap ∧ z ≠ d.x ∧ z ≠ y ∧ d.parList.getD z d.cap = d.x ∧
          d.blList.getD z 0 = d.bz_.card ∧ d.bz_.card ≤ B ∧
          flatRow d.bagFlat B z = encodeBagRow B d.bz_ ∧
          StateRep d.ell (d.bz_ ∩ d.HB.verts) d.qz (flatRow d.stateFlat d.S z)) ∧
        CtxOk d.ell d.ctx ∧ ExtraPre d.toEvalIn ∧ 1 ≤ d.scrWords ∧
        1 + max lh rh < 2 ^ ws ∧ 1 + ls + rs < 2 ^ ws ∧ lc + rc + B < 2 ^ ws ∧
        d.cap + d.cap * (B * B) + d.cap * d.S + 3 * B + d.scrWords + 64 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pHeight d.hList * Assn.list pSize d.sList * Assn.list pCmp d.cList *
      Assn.list pState d.stateFlat * Assn.list pCtx d.ctx *
      Assn.block pScr (3 * B + d.scrWords)
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pState : ℕ) (pCtx : ℕ) (pScr : ℕ) (sOut : List ℕ),
      let B := d.ell + 1
      let l := d.leftList.getD d.x d.cap
      let r := d.rightList.getD d.x d.cap
      let lh := if l < d.cap then d.hList.getD l 0 else 0
      let rh := if r < d.cap then d.hList.getD r 0 else 0
      let ls := if l < d.cap then d.sList.getD l 0 else 0
      let rs := if r < d.cap then d.sList.getD r 0 else 0
      let lc := if l < d.cap then d.cList.getD l 0 else 0
      let rc := if r < d.cap then d.cList.getD r 0 else 0
      let adhX : Finset ℕ := if d.parList.getD d.x d.cap = d.cap then ∅ else d.HB.verts ∩ d.bp
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
          d.cap, d.ell, d.S, d.x, pCtx, pScr] ∧
        sOut.length = d.S ∧ StateRep d.ell adhX (tdAutEvalResult A d.toEvalIn) sOut⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pHeight (d.hList.set d.x (1 + max lh rh)) *
      Assn.list pSize (d.sList.set d.x (1 + ls + rs)) *
      Assn.list pCmp (d.cList.set d.x (lc + rc + (d.HB.verts.card - adhX.card))) *
      Assn.list pState (flatSetRow d.stateFlat d.S d.x sOut) *
      Assn.list pCtx d.ctx *
      Assn.block pScr (3 * B + d.scrWords)

private lemma tdRecomputeNode_scr_split2 (pScr B scrWords : ℕ) :
    Assn.block pScr (3 * B + scrWords) =
      Assn.block pScr B * Assn.block (pScr + B) (2 * B + scrWords) := by
  have h1 : 3 * B + scrWords = B + (2 * B + scrWords) := by wr_omega
  rw [h1, Assn.block_add]

set_option maxHeartbeats 800000 in
theorem tdRecomputeNode_meets {Q : Type*} {ws : ℕ} {prog : Program}
    {f statsP eval0P eval1P eval2P : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {Tstats Tadh : ℕ → ℕ} {Teval : TDAutEvalIn Q → ℕ}
    (hp : prog.procs[f]? = some (tdRecomputeNode statsP eval0P eval1P eval2P))
    (hstats : Meets ws prog statsP ((tdRecomputeStatsSpec ws).withCost fun d _ => Tstats d.B))
    (heval0 : Meets ws prog eval0P ((tdEvalLeafSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Teval d.ev + 80))
    (heval1 : Meets ws prog eval1P ((tdEvalUnarySpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Tadh (d.ev.ell + 1) + Teval d.ev + 100))
    (heval2 : Meets ws prog eval2P ((tdEvalBinarySpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => 2 * Tadh (d.ev.ell + 1) + Teval d.ev + 130)) :
    Meets ws prog f ((tdRecomputeNodeSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      Tstats (d.ell + 1) + 2 * Tadh (d.ell + 1) + Teval d.toEvalIn + 220) := by
  sep_enter d with hx hplen hllen hrlen hbllen hbaglen hedgelen hhlen hslen hclen hstatelen
    hpar_le hHBcan hHBcard hblx hbagx hedgex hpar_data hy_data hz_data hctx hextra hscr1 hws_h hws_s hws_c hws
  sep_apply (show Assn.block pScr (3 * (d.ell + 1) + d.scrWords) =
    ⨆ initScr : List ℕ, ⌜initScr.length = 3 * (d.ell + 1) + d.scrWords⌝ * Assn.list pScr initScr from rfl)
  sep_words
  wr_set B := d.ell + 1
  have hB_pos : 0 < B := Nat.succ_pos d.ell
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cap * B ≤ d.cap * (B * B) := Nat.mul_le_mul_left d.cap hB_le_BB
  have hscr_end : pScr + (3 * B + d.scrWords) ≤ 2 ^ ws := by
    have := hwords_12 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pScr) h)
  sep_apply (tdRecomputeNode_scr_split2 pScr B d.scrWords)
  have hpL_x : pLeft + d.x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_x : pRight + d.x < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- B := ell + 1
  try subst B_1
  sep_step -- pAdhX := pScr
  try subst pAdhX
  sep_step -- pRest := pScr + B
  try subst pRest
  have hws_stats : d.cap + d.cap * B + 2 * B + 32 < 2 ^ ws := by wr_omega
  have hpar_data' : d.parList.getD d.x d.cap < d.cap →
      d.parList.getD d.x d.cap ≠ d.x ∧
      flatRow d.bagFlat B d.x = encodeBagRow B d.HB.verts ∧
      d.blList.getD (d.parList.getD d.x d.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.x d.cap) = encodeBagRow B d.bp := fun h =>
    let ⟨h1, h2, h3, h4⟩ := hpar_data h; ⟨h1, hbagx, h2, h3, h4⟩
  sep_step from (TdStatsIn.mk d.cap B d.x d.parList d.leftList d.rightList d.blList d.bagFlat
    d.hList d.sList d.cList d.HB.verts d.bp)
  wr_set l := d.leftList.getD d.x d.cap with hl_def
  wr_set r := d.rightList.getD d.x d.cap with hr_def
  have hl_get : d.leftList[d.x]'(by wr_omega) = l := by simp [l, show d.x < d.leftList.length by wr_omega]
  have hr_get : d.rightList[d.x]'(by wr_omega) = r := by simp [r, show d.x < d.rightList.length by wr_omega]
  wr_set adhX : Finset ℕ := if d.parList.getD d.x d.cap = d.cap then ∅ else d.HB.verts ∩ d.bp
  have hadhX_sub : adhX ⊆ d.HB.verts := by
    dsimp only [adhX]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hadhX_le : adhX.card ≤ B := le_trans (Finset.card_le_card hadhX_sub) hHBcard
  obtain ⟨ev, hev⟩ : ∃ ev : TDAutEvalIn Q, ev = d.toEvalIn := ⟨d.toEvalIn, rfl⟩
  have hev_ell : ev.ell = d.ell := by rw [hev]; rfl
  have hev_S : ev.S = d.S := by rw [hev]; rfl
  have hev_scr : ev.scrWords = d.scrWords := by rw [hev]; rfl
  have hev_HB : ev.HB = d.HB := by rw [hev]; rfl
  have hev_X : ev.X = adhX := by rw [hev]; rfl
  have hev_qy : ev.qy = d.qy := by rw [hev]; rfl
  have hev_qz : ev.qz = d.qz := by rw [hev]; rfl
  have hev_ctx : ev.ctx = d.ctx := by rw [hev]; rfl
  have hbaglen_ev : d.bagFlat.length = d.cap * (ev.ell + 1) := by rw [hev_ell]; exact hbaglen
  have hedgelen_ev : d.edgesFlat.length = d.cap * ((ev.ell + 1) * (ev.ell + 1)) := by rw [hev_ell]; exact hedgelen
  have hstatelen_ev : d.stateFlat.length = d.cap * ev.S := by rw [hev_S]; exact hstatelen
  have hHBcan_ev : ev.HB.IsCanonical := by rw [hev_HB]; exact hHBcan
  have hHBcard_ev : ev.HB.verts.card ≤ ev.ell + 1 := by rw [hev_ell, hev_HB]; exact hHBcard
  have hXsub_ev : ev.X ⊆ ev.HB.verts := by rw [hev_X, hev_HB]; exact hadhX_sub
  have hblx_ev : d.blList.getD d.x 0 = ev.HB.verts.card := by rw [hev_HB]; exact hblx
  have hbagx_ev : flatRow d.bagFlat (ev.ell + 1) d.x = encodeBagRow (ev.ell + 1) ev.HB.verts := by
    rw [hev_ell, hev_HB]; exact hbagx
  have hedgex_ev : flatRow d.edgesFlat ((ev.ell + 1) * (ev.ell + 1)) d.x = encodeClAdj (ev.ell + 1) ev.HB := by
    rw [hev_ell, hev_HB]; exact hedgex
  have hctx_ev : CtxOk ev.ell ev.ctx := by rw [hev_ell, hev_ctx]; exact hctx
  have hextra_ev : ExtraPre ev := by rw [hev]; exact hextra
  have hscr1_ev : 1 ≤ ev.scrWords := by rw [hev_scr]; exact hscr1
  have hws_ev : d.cap + d.cap * ((ev.ell + 1) * (ev.ell + 1)) + d.cap * ev.S + 3 * (ev.ell + 1) + ev.scrWords + 64 < 2 ^ ws := by
    rw [hev_ell, hev_S, hev_scr]; exact hws
  have hTev_eq : Teval ev = Teval d.toEvalIn := by rw [hev]
  have hTadh_ev : Tadh (ev.ell + 1) = Tadh B := by rw [hev_ell]
  have hkAdhX_ev : kAdhX = ev.X.card := by rw [hkAdhX, hev_X]
  sep_apply (show Assn.list pScr (adhX.sort (· ≤ ·)) = Assn.list pScr (ev.X.sort (· ≤ ·)) from by rw [hev_X])
  sep_apply (show Assn.list pCtx d.ctx = Assn.list pCtx ev.ctx from by rw [hev_ctx])
  sep_apply (show Assn.block (pScr + B) (2 * B + d.scrWords) = Assn.block (pScr + B) (2 * (ev.ell + 1) + ev.scrWords) from by
    rw [hev_ell, hev_scr])
  sep_step -- l := mem[pLeft + x]
  try subst l_1
  sep_step -- r := mem[pRight + x]
  try subst r_1
  sep_step -- if l < cap
  · have hl_lt : l < d.cap := by rw [← hl_get]; exact hcond
    sep_step -- if r < cap
    · -- Binary: `(2, l, r)`
      have hr_lt : r < d.cap := by rw [← hr_get]; exact hcond_1
      have hord : tdChildOrder d.cap l r = (2, l, r) := by simp [tdChildOrder, hl_lt, hr_lt]
      obtain ⟨hy_lt, hy_ne, hy_par, hbly, hbyB, hbagy, hsty⟩ := hy_data (by simp [hord])
      obtain ⟨hz_lt, hz_ne, hzy_ne, hz_par, hblz, hbzB, hbagz, hstz⟩ := hz_data (by simp [hord])
      simp only [hord] at hy_lt hy_ne hy_par hbly hbyB hbagy hsty hz_lt hz_ne hzy_ne hz_par hblz hbzB hbagz hstz
      have hev_2 : ev.arity = 2 ∧ ev.Y_adh = d.by_ ∩ ev.HB.verts ∧ ev.Z_adh = d.bz_ ∩ ev.HB.verts ∧
          ev.sy = flatRow d.stateFlat ev.S l ∧ ev.sz = flatRow d.stateFlat ev.S r := by
        rw [hev]; dsimp only [TdRecomputeNodeIn.toEvalIn]; rw [← hl_def, ← hr_def, hord]; simp
      obtain ⟨hev_ar, hev_Y, hev_Z, hev_sy, hev_sz⟩ := hev_2
      have hbyB_ev : d.by_.card ≤ ev.ell + 1 := by rw [hev_ell]; exact hbyB
      have hbzB_ev : d.bz_.card ≤ ev.ell + 1 := by rw [hev_ell]; exact hbzB
      have hbagy_ev : flatRow d.bagFlat (ev.ell + 1) l = encodeBagRow (ev.ell + 1) d.by_ := by rw [hev_ell]; exact hbagy
      have hbagz_ev : flatRow d.bagFlat (ev.ell + 1) r = encodeBagRow (ev.ell + 1) d.bz_ := by rw [hev_ell]; exact hbagz
      have hsty_ev : StateRep ev.ell ev.Y_adh ev.qy ev.sy := by
        rw [hev_ell, hev_Y, hev_HB, hev_qy, hev_sy, hev_S]; exact hsty
      have hstz_ev : StateRep ev.ell ev.Z_adh ev.qz ev.sz := by
        rw [hev_ell, hev_Z, hev_HB, hev_qz, hev_sz, hev_S]; exact hstz
      sep_step from (TdEvalBinaryIn.mk d.cap d.x l r d.parList d.blList d.bagFlat d.edgesFlat d.stateFlat d.by_ d.bz_ ev)
      sep_apply (show Assn.list pScr (ev.X.sort (· ≤ ·)) = Assn.list pScr (adhX.sort (· ≤ ·)) from by rw [hev_X])
      sep_apply (show Assn.list pCtx ev.ctx = Assn.list pCtx d.ctx from by rw [hev_ctx])
      sep_apply (show Assn.block (pScr + B) (2 * (ev.ell + 1) + ev.scrWords) = Assn.block (pScr + B) (2 * B + d.scrWords) from by
        rw [hev_ell, hev_scr])
      sep_apply (show Assn.list pState (flatSetRow d.stateFlat ev.S d.x sOut) =
        Assn.list pState (flatSetRow d.stateFlat d.S d.x sOut) from by rw [hev_S])
      sep_apply (list_block_le_block_pd (p := pScr) (l := adhX.sort (· ≤ ·)) (Finset.length_sort _) hadhX_le)
      sep_apply (tdRecomputeNode_scr_split2 pScr B d.scrWords).symm
      have hsOut_rep' : StateRep d.ell adhX (tdAutEvalResult A d.toEvalIn) sOut := by
        rw [← hev, ← hev_ell, ← hev_X]; assumption
      sep_step -- return 0
    · -- Unary left: `(1, l, cap)`
      have hr_nlt : ¬ r < d.cap := by rw [← hr_get]; wr_omega
      have hord : tdChildOrder d.cap l r = (1, l, d.cap) := by simp [tdChildOrder, hl_lt, hr_nlt]
      obtain ⟨hy_lt, hy_ne, hy_par, hbly, hbyB, hbagy, hsty⟩ := hy_data (by simp [hord])
      simp only [hord] at hy_lt hy_ne hy_par hbly hbyB hbagy hsty
      have hev_1 : ev.arity = 1 ∧ ev.Y_adh = d.by_ ∩ ev.HB.verts ∧ ev.Z_adh = ∅ ∧
          ev.sy = flatRow d.stateFlat ev.S l := by
        rw [hev]; dsimp only [TdRecomputeNodeIn.toEvalIn]; rw [← hl_def, ← hr_def, hord]; simp
      obtain ⟨hev_ar, hev_Y, hev_Z, hev_sy⟩ := hev_1
      have hbyB_ev : d.by_.card ≤ ev.ell + 1 := by rw [hev_ell]; exact hbyB
      have hbagy_ev : flatRow d.bagFlat (ev.ell + 1) l = encodeBagRow (ev.ell + 1) d.by_ := by rw [hev_ell]; exact hbagy
      have hsty_ev : StateRep ev.ell ev.Y_adh ev.qy ev.sy := by
        rw [hev_ell, hev_Y, hev_HB, hev_qy, hev_sy, hev_S]; exact hsty
      sep_step from (TdEvalUnaryIn.mk d.cap d.x l d.parList d.blList d.bagFlat d.edgesFlat d.stateFlat d.by_ ev)
      sep_apply (show Assn.list pScr (ev.X.sort (· ≤ ·)) = Assn.list pScr (adhX.sort (· ≤ ·)) from by rw [hev_X])
      sep_apply (show Assn.list pCtx ev.ctx = Assn.list pCtx d.ctx from by rw [hev_ctx])
      sep_apply (show Assn.block (pScr + B) (2 * (ev.ell + 1) + ev.scrWords) = Assn.block (pScr + B) (2 * B + d.scrWords) from by
        rw [hev_ell, hev_scr])
      sep_apply (show Assn.list pState (flatSetRow d.stateFlat ev.S d.x sOut) =
        Assn.list pState (flatSetRow d.stateFlat d.S d.x sOut) from by rw [hev_S])
      sep_apply (list_block_le_block_pd (p := pScr) (l := adhX.sort (· ≤ ·)) (Finset.length_sort _) hadhX_le)
      sep_apply (tdRecomputeNode_scr_split2 pScr B d.scrWords).symm
      have hsOut_rep' : StateRep d.ell adhX (tdAutEvalResult A d.toEvalIn) sOut := by
        rw [← hev, ← hev_ell, ← hev_X]; assumption
      sep_step -- return 0
  · have hl_nlt : ¬ l < d.cap := by rw [← hl_get]; wr_omega
    sep_step -- if r < cap
    · -- Unary right: `(1, r, cap)`
      have hr_lt : r < d.cap := by rw [← hr_get]; exact hcond_1
      have hord : tdChildOrder d.cap l r = (1, r, d.cap) := by simp [tdChildOrder, hl_nlt, hr_lt]
      obtain ⟨hy_lt, hy_ne, hy_par, hbly, hbyB, hbagy, hsty⟩ := hy_data (by simp [hord])
      simp only [hord] at hy_lt hy_ne hy_par hbly hbyB hbagy hsty
      have hev_1 : ev.arity = 1 ∧ ev.Y_adh = d.by_ ∩ ev.HB.verts ∧ ev.Z_adh = ∅ ∧
          ev.sy = flatRow d.stateFlat ev.S r := by
        rw [hev]; dsimp only [TdRecomputeNodeIn.toEvalIn]; rw [← hl_def, ← hr_def, hord]; simp
      obtain ⟨hev_ar, hev_Y, hev_Z, hev_sy⟩ := hev_1
      have hbyB_ev : d.by_.card ≤ ev.ell + 1 := by rw [hev_ell]; exact hbyB
      have hbagy_ev : flatRow d.bagFlat (ev.ell + 1) r = encodeBagRow (ev.ell + 1) d.by_ := by rw [hev_ell]; exact hbagy
      have hsty_ev : StateRep ev.ell ev.Y_adh ev.qy ev.sy := by
        rw [hev_ell, hev_Y, hev_HB, hev_qy, hev_sy, hev_S]; exact hsty
      sep_step from (TdEvalUnaryIn.mk d.cap d.x r d.parList d.blList d.bagFlat d.edgesFlat d.stateFlat d.by_ ev)
      sep_apply (show Assn.list pScr (ev.X.sort (· ≤ ·)) = Assn.list pScr (adhX.sort (· ≤ ·)) from by rw [hev_X])
      sep_apply (show Assn.list pCtx ev.ctx = Assn.list pCtx d.ctx from by rw [hev_ctx])
      sep_apply (show Assn.block (pScr + B) (2 * (ev.ell + 1) + ev.scrWords) = Assn.block (pScr + B) (2 * B + d.scrWords) from by
        rw [hev_ell, hev_scr])
      sep_apply (show Assn.list pState (flatSetRow d.stateFlat ev.S d.x sOut) =
        Assn.list pState (flatSetRow d.stateFlat d.S d.x sOut) from by rw [hev_S])
      sep_apply (list_block_le_block_pd (p := pScr) (l := adhX.sort (· ≤ ·)) (Finset.length_sort _) hadhX_le)
      sep_apply (tdRecomputeNode_scr_split2 pScr B d.scrWords).symm
      have hsOut_rep' : StateRep d.ell adhX (tdAutEvalResult A d.toEvalIn) sOut := by
        rw [← hev, ← hev_ell, ← hev_X]; assumption
      sep_step -- return 0
    · -- Leaf: `(0, cap, cap)`
      have hr_nlt : ¬ r < d.cap := by rw [← hr_get]; wr_omega
      have hord : tdChildOrder d.cap l r = (0, d.cap, d.cap) := by simp [tdChildOrder, hl_nlt, hr_nlt]
      have hev_0 : ev.arity = 0 ∧ ev.Y_adh = ∅ ∧ ev.Z_adh = ∅ := by
        rw [hev]; dsimp only [TdRecomputeNodeIn.toEvalIn]; rw [← hl_def, ← hr_def, hord]; simp
      obtain ⟨hev_ar, hev_Y, hev_Z⟩ := hev_0
      sep_step from (TdEvalLeafIn.mk d.cap d.x d.blList d.bagFlat d.edgesFlat d.stateFlat ev)
      sep_apply (show Assn.list pScr (ev.X.sort (· ≤ ·)) = Assn.list pScr (adhX.sort (· ≤ ·)) from by rw [hev_X])
      sep_apply (show Assn.list pCtx ev.ctx = Assn.list pCtx d.ctx from by rw [hev_ctx])
      sep_apply (show Assn.block (pScr + B) (2 * (ev.ell + 1) + ev.scrWords) = Assn.block (pScr + B) (2 * B + d.scrWords) from by
        rw [hev_ell, hev_scr])
      sep_apply (show Assn.list pState (flatSetRow d.stateFlat ev.S d.x sOut) =
        Assn.list pState (flatSetRow d.stateFlat d.S d.x sOut) from by rw [hev_S])
      sep_apply (list_block_le_block_pd (p := pScr) (l := adhX.sort (· ≤ ·)) (Finset.length_sort _) hadhX_le)
      sep_apply (tdRecomputeNode_scr_split2 pScr B d.scrWords).symm
      have hsOut_rep' : StateRep d.ell adhX (tdAutEvalResult A d.toEvalIn) sOut := by
        rw [← hev, ← hev_ell, ← hev_X]; assumption
      sep_step -- return 0

/-! ### 5. Composed Deterministic Module `prefixDataMod` -/

/-- Core flat-TD module (parameterized by the automaton evaluator name `evalName`). -/
def prefixDataMod (evalName : String) : Module String :=
  ⟨[
    ("tdGetOrZero", fun _ => tdGetOrZero),
    ("tdWriteCmp", fun _ => tdWriteCmp),
    ("tdSortedInter", fun _ => tdSortedInter),
    ("tdAdhesion", fun i => tdAdhesion (i "tdSortedInter")),
    ("tdRecomputeStats", fun i => tdRecomputeStats (i "tdGetOrZero") (i "tdAdhesion") (i "tdWriteCmp")),
    ("tdEvalLeaf", fun i => tdEvalLeaf (i evalName)),
    ("tdEvalUnary", fun i => tdEvalUnary (i "tdAdhesion") (i evalName)),
    ("tdEvalBinary", fun i => tdEvalBinary (i "tdAdhesion") (i evalName)),
    ("tdRecomputeNode", fun i => tdRecomputeNode (i "tdRecomputeStats")
      (i "tdEvalLeaf") (i "tdEvalUnary") (i "tdEvalBinary"))
  ]⟩

theorem prefixDataMod_noRand (evalName : String) : (prefixDataMod evalName).NoRand := by
  wram_no_rand

end PrefixDataProcs

end MinorDecomp.Dyn
