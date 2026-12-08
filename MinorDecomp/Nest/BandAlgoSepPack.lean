/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WordRAM.Sep.Exec
import WordRAM.Sep.Assn
import MinorDecomp.Wram.FastArithHook

/-!
# O(1)-Node Frame Packing Combinators for Symbolic Execution (`BandAlgoSepPack`)

Provides lightweight, `O(1)`-proof-node combinators for shrinking wide `_meets` proofs:

* `se_abstract_post`: replaces a large postcondition `Q` by a single free variable `Q'` across
  intermediate `sep_step`s, restoring `Q` only before the final entailment.
* `se_hide_mask`: partitions an arbitrary (possibly non-contiguous) atom list `Hs` via a `List Bool`
  mask into kept atoms and a single free variable `H : Assn` representing all hidden atoms, using
  one inductive lemma (`listFilterBy_prod`) rather than `O(n²)` `ac_rfl` permutations.
* `se_unpack_idx`: restores a hidden atom `H` at index `k` of `Hs` back into its constituent list.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- Abstract the postcondition `Q` of an `SE` goal into a single variable `Q'`. -/
theorem se_abstract_post {w : ℕ} {p : Program} {names : List String} {args : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names args c Hs s Q') :
    SE w p names args c Hs s Q :=
  h Q rfl

/-- Split a list of assertions by a boolean mask: `true` keeps the atom in the first list, `false`
moves it to the second (hidden) list. Excess atoms past the mask go to the second list. -/
def listFilterBy : List Bool → List Assn → List Assn × List Assn
  | [], xs => ([], xs)
  | _, [] => ([], [])
  | true :: bs, x :: xs =>
      let r := listFilterBy bs xs
      (x :: r.1, r.2)
  | false :: bs, x :: xs =>
      let r := listFilterBy bs xs
      (r.1, x :: r.2)

theorem listFilterBy_prod (bs : List Bool) (xs : List Assn) :
    xs.prod = (listFilterBy bs xs).1.prod * (listFilterBy bs xs).2.prod := by
  induction bs generalizing xs with
  | nil => simp [listFilterBy]
  | cons b bs ih =>
    cases xs with
    | nil => simp [listFilterBy]
    | cons x xs =>
      cases b
      · simp only [listFilterBy, List.prod_cons]
        rw [ih xs]
        ac_rfl
      · simp only [listFilterBy, List.prod_cons]
        rw [ih xs, mul_assoc]

/-- Hide an arbitrary subset of atoms of `Hs` (those marked `false` in `bs`, plus any tail beyond
`bs.length`) behind a single free variable `H : Assn` placed at the end of `Hs`. -/
theorem se_hide_mask {w : ℕ} {p : Program} {names : List String} {args : List ℕ}
    {c : ℤ} (bs : List Bool) {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ H : Assn, H = (listFilterBy bs Hs).2.prod →
      SE w p names args c ((listFilterBy bs Hs).1 ++ [H]) s Q) :
    SE w p names args c Hs s Q := by
  have h1 := h (listFilterBy bs Hs).2.prod rfl
  unfold SE at h1 ⊢
  have hprod : ((listFilterBy bs Hs).1 ++ [(listFilterBy bs Hs).2.prod]).prod = Hs.prod := by
    rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← listFilterBy_prod bs Hs]
  rwa [hprod] at h1

/-- Split a list of assertions by a list of kept 0-based indices: indices in `keep` stay in the
first list, all others move to the second (hidden) list. -/
def listFilterIdx (keep : List ℕ) (i : ℕ) : List Assn → List Assn × List Assn
  | [] => ([], [])
  | x :: xs =>
      let r := listFilterIdx keep (i + 1) xs
      if keep.contains i then (x :: r.1, r.2) else (r.1, x :: r.2)

theorem listFilterIdx_prod (keep : List ℕ) (i : ℕ) (xs : List Assn) :
    xs.prod = (listFilterIdx keep i xs).1.prod * (listFilterIdx keep i xs).2.prod := by
  induction xs generalizing i with
  | nil => simp [listFilterIdx]
  | cons x xs ih =>
    simp only [listFilterIdx, List.prod_cons]
    split_ifs
    · simp only [List.prod_cons]; rw [ih (i + 1), mul_assoc]
    · simp only [List.prod_cons]; rw [ih (i + 1)]; ac_rfl

/-- Keep only the atoms at 0-based indices `keep` in `Hs`; hide all other atoms behind a single
free variable `H : Assn` appended at the end of `Hs`. -/
theorem se_keep_indices {w : ℕ} {p : Program} {names : List String} {args : List ℕ}
    {c : ℤ} (keep : List ℕ) {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ H : Assn, H = (listFilterIdx keep 0 Hs).2.prod →
      SE w p names args c ((listFilterIdx keep 0 Hs).1 ++ [H]) s Q) :
    SE w p names args c Hs s Q := by
  have h1 := h (listFilterIdx keep 0 Hs).2.prod rfl
  unfold SE at h1 ⊢
  have hprod : ((listFilterIdx keep 0 Hs).1 ++ [(listFilterIdx keep 0 Hs).2.prod]).prod =
      Hs.prod := by
    rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← listFilterIdx_prod keep 0 Hs]
  rwa [hprod] at h1

/-- Unpack a hidden atom `R` located at index `k` of `Hs` back into its constituent list `rest`. -/
theorem se_unpack_idx {w : ℕ} {p : Program} {names : List String} {args : List ℕ}
    {c : ℤ} (k : ℕ) {Hs rest : List Assn} {R : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hk : Hs[k]? = some R) (hR : R = rest.prod)
    (h : SE w p names args c (Hs.take k ++ rest ++ Hs.drop (k + 1)) s Q) :
    SE w p names args c Hs s Q := by
  unfold SE at h ⊢
  have hlt : k < Hs.length := (List.getElem?_eq_some_iff.mp hk).1
  have hget : Hs[k] = R := by simpa [hlt] using hk
  have hHs : Hs = Hs.take k ++ R :: Hs.drop (k + 1) := by
    have h1 : Hs = Hs.take k ++ Hs.drop k := (List.take_append_drop k Hs).symm
    rw [List.drop_eq_getElem_cons hlt, hget] at h1
    exact h1
  have hprod : Hs.prod = (Hs.take k ++ rest ++ Hs.drop (k + 1)).prod := by
    conv_lhs => rw [hHs]
    simp only [List.prod_append, List.prod_cons, hR, mul_assoc]
  rwa [hprod]

/-- Unpack a hidden atom `R` at index `k` into `List.prod`-free form when `rest` is a product
(or unpack and discard via `NoDebt`). -/
theorem assn_noDebt_of_eq {R : Assn} {xs : List Assn} (hR : R = xs.prod)
    (h : ∀ x ∈ xs, x.NoDebt) : R.NoDebt := by
  subst hR
  induction xs with
  | nil => exact Assn.noDebt_one
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (h x (List.mem_cons_self ..)).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end

end MinorDecomp
