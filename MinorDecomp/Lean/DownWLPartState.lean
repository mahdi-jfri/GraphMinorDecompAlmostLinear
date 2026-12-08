module

public import MinorDecomp.Lean.DownWLPartMath
public import MinorDecomp.Lean.LocalSearchWl
import MinorDecomp.Wram.FastArithHook

/-!
# The state of the program of Lemma 9.6

The program of Lemma 9.6 keeps the parts `D ++ P` of `A` (`PwInv`) as consecutive segments of
one array. The parts in `D` come first and end at the cursor `d = |D.flatten|`. A stack holds
the ends of the parts of `P`, the first part of `P` on top, and an output array holds the ends of
the parts of `D`. This file has the facts that the program needs about this state.

* `pwEnds d Q` lists the ends of the segments of the parts `Q` laid out from `d`. The stack holds
  `(pwEnds d P).reverse` and the output holds `pwEnds 0 D`. The lemmas `pw_stack_top`,
  `pw_stack_push`, `pw_stack_pop` and `pw_out_push` follow the stack and the output through a
  split and a finished part.
* `PwInv.part_sublist` places the first part of `P` inside `A`, so it has no repeated hyperedge,
  is at most as long as `A`, and has smaller sums `lsSumInc` and `lsSumSq` than `A`
  (`PwInv.part_facts`). `PwInv.length_le` bounds the number of parts by `|A|`.
* `pwWlBound β r n` bounds the cost of Lemma 7.2 on any part, by `lsWlCost_le` and
  `lsBipCost_le` (`lsWlCost_part_le`).
* Each test takes a fresh work area for Lemma 7.2 of `pwBlk sI sQ` cells from a tank
  (`pw_carve`).
-/

public section

open WordRAM WordRAM.Sep

namespace MinorDecomp

namespace DownWL

variable {G : HGraph ℕ ℕ}

/-! ## The ends of the segments -/

/-- The ends of the segments of the parts `Q` laid out one after the other from `d`. -/
@[expose] def pwEnds : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | d, C :: Q => (d + C.length) :: pwEnds (d + C.length) Q

@[simp] lemma pwEnds_nil (d : ℕ) : pwEnds d [] = [] := rfl

@[simp] lemma pwEnds_cons (d : ℕ) (C : List ℕ) (Q : List (List ℕ)) :
    pwEnds d (C :: Q) = (d + C.length) :: pwEnds (d + C.length) Q := rfl

@[simp] lemma length_pwEnds (d : ℕ) (Q : List (List ℕ)) : (pwEnds d Q).length = Q.length := by
  induction Q generalizing d with
  | nil => rfl
  | cons C Q ih => simp [ih]

lemma pwEnds_append (d : ℕ) (Q R : List (List ℕ)) :
    pwEnds d (Q ++ R) = pwEnds d Q ++ pwEnds (d + Q.flatten.length) R := by
  induction Q generalizing d with
  | nil => simp
  | cons C Q ih => simp [ih, Nat.add_assoc]

/-! ## The stack and the output -/

/-- The top of the stack is the end of the first part of `P`. -/
lemma pw_stack_top {stk : List ℕ} {d : ℕ} {C : List ℕ} {P : List (List ℕ)}
    (hs : stk.take (P.length + 1) = (pwEnds d (C :: P)).reverse)
    (hlen : P.length < stk.length) : stk[P.length] = d + C.length := by
  have h1 : stk[P.length] = (stk.take (P.length + 1))[P.length]'(by simp; wr_omega) := by
    simp
  rw [h1]
  simp only [hs, pwEnds_cons, List.reverse_cons]
  rw [List.getElem_append_right (by simp)]
  simp

/-- A split of the first part `C` into `B₁` and `B₂` pushes the end of `B₁`. -/
lemma pw_stack_push {stk : List ℕ} {d : ℕ} {C B₁ B₂ : List ℕ} {P : List (List ℕ)}
    (hs : stk.take (P.length + 1) = (pwEnds d (C :: P)).reverse)
    (hB : B₁.length + B₂.length = C.length) (hlen : P.length + 1 < stk.length) :
    (stk.set (P.length + 1) (d + B₁.length)).take (P.length + 2) =
      (pwEnds d (B₁ :: B₂ :: P)).reverse := by
  have h1 : (stk.set (P.length + 1) (d + B₁.length)).take (P.length + 2) =
      stk.take (P.length + 1) ++ [d + B₁.length] := by
    rw [List.take_set, show P.length + 2 = (P.length + 1) + 1 from rfl, List.take_add_one]
    rw [List.getElem?_eq_getElem hlen]
    simp only [Option.toList_some]
    rw [List.set_append_right _ _ (by simp only [List.length_take]; wr_omega)]
    simp [Nat.min_eq_left (by wr_omega : P.length + 1 ≤ stk.length)]
  rw [h1, hs]
  simp only [pwEnds_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [show d + B₁.length + B₂.length = d + C.length by wr_omega]

/-- A finished first part leaves the stack with the ends of the rest. -/
lemma pw_stack_pop {stk : List ℕ} {d : ℕ} {C : List ℕ} {P : List (List ℕ)}
    (hs : stk.take (P.length + 1) = (pwEnds d (C :: P)).reverse) :
    stk.take P.length = (pwEnds (d + C.length) P).reverse := by
  have h1 : stk.take P.length = (stk.take (P.length + 1)).take P.length := by
    rw [List.take_take]; congr 1; wr_omega
  rw [h1, hs]
  simp only [pwEnds_cons, List.reverse_cons]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- A finished part `C` adds its end to the output. -/
lemma pw_out_push {o : List ℕ} {D : List (List ℕ)} {C : List ℕ}
    (ho : o.take D.length = pwEnds 0 D) (hlen : D.length < o.length) :
    (o.set D.length (D.flatten.length + C.length)).take (D.length + 1) = pwEnds 0 (D ++ [C]) := by
  rw [List.take_set, List.take_add_one, List.getElem?_eq_getElem hlen]
  simp only [Option.toList_some]
  rw [List.set_append_right _ _ (by simp only [List.length_take]; wr_omega)]
  simp [ho, pwEnds_append]

/-! ## The first part of `P` -/

private lemma sum_map_le_of_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) (f : ℕ → ℕ) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; wr_omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; wr_omega

/-- The first part of `P` is a piece of the array of all parts. -/
lemma pw_part_sublist (D P : List (List ℕ)) (C : List ℕ) :
    C.Sublist (D ++ C :: P).flatten := by
  simp only [List.flatten_append, List.flatten_cons]
  exact (List.sublist_append_left C _).trans (List.sublist_append_right _ _)

/-- The parts are non-empty and list `A`, so there are at most `|A|` of them. -/
lemma PwInv.length_le {kk : ℕ} {A : List ℕ} {D P : List (List ℕ)} (hI : PwInv G kk A D P) :
    (D ++ P).length ≤ A.length := by
  rw [← hI.perm.length_eq]
  have key : ∀ Q : List (List ℕ), (∀ C ∈ Q, C ≠ []) → Q.length ≤ Q.flatten.length := by
    intro Q hQ
    induction Q with
    | nil => simp
    | cons C Q ih =>
      have h1 := hQ C (by simp)
      have h2 : 1 ≤ C.length := List.length_pos_iff.mpr h1
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have := ih fun X hX => hQ X (by simp [hX])
      wr_omega
  exact key _ hI.ne

/-- The facts about the first part `C` of `P` that Lemma 7.2 needs: no repeated hyperedge, only
hyperedges of `A`, at most `|A|` hyperedges, and sums at most those of `A`. -/
lemma PwInv.part_facts {kk : ℕ} {A C : List ℕ} {D P : List (List ℕ)}
    (hI : PwInv G kk A D (C :: P))
    (hnd : A.Nodup) :
    C.Nodup ∧ (∀ e ∈ C, e ∈ A) ∧ C.length ≤ A.length ∧
      lsSumInc G C ≤ lsSumInc G A ∧ lsSumSq G C ≤ lsSumSq G A := by
  have hsub := pw_part_sublist D P C
  have hp := hI.perm
  refine ⟨hsub.nodup (hp.nodup_iff.mpr hnd), fun e he => hp.subset (hsub.subset he),
    hp.length_eq ▸ hsub.length_le, ?_, ?_⟩
  · unfold lsSumInc
    rw [← (hp.map _).sum_eq]
    exact sum_map_le_of_sublist hsub _
  · unfold lsSumSq
    rw [← (hp.map _).sum_eq]
    exact sum_map_le_of_sublist hsub _

/-! ## The cost of one test -/

/-- A bound on the cost of Lemma 7.2 on a part of order at most `β`, with at most `n` hyperedges
of at most `r` vertices each. -/
@[expose] def pwWlBound (β r n : ℕ) : ℕ :=
  32000 * ((β + 1) * (β + 1)) * 6 ^ β * ((r + 1) * (r + 1) * (n + 1))

/-- Lemma 7.2 on a part `C` costs at most `pwWlBound β r n`. -/
lemma lsWlCost_part_le {C : List ℕ} {β r n k : ℕ} (hβ : G.lam C.toFinset ≤ β)
    (hn : C.length ≤ n) (hr : ∀ e ∈ C, (G.inc e).card ≤ r) :
    lsWlCost G C k ≤ pwWlBound β r n := by
  have h1 := lsWlCost_le G C k
  have h2 := lsBipCost_le G C hr
  wr_set c := G.lam C.toFinset
  have h3 : (c + 1) * (c + 1) ≤ (β + 1) * (β + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h4 : 6 ^ c ≤ 6 ^ β := Nat.pow_le_pow_right (by norm_num) hβ
  have h5 : (r + 1) * (r + 1) * (C.length + 1) ≤ (r + 1) * (r + 1) * (n + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  calc lsWlCost G C k ≤ 4 * (c + 1) * (c + 1) * lsBipCost G C := h1
    _ ≤ 4 * (c + 1) * (c + 1) * (8000 * 6 ^ c * ((r + 1) * (r + 1) * (C.length + 1))) :=
        Nat.mul_le_mul_left _ h2
    _ = 32000 * ((c + 1) * (c + 1)) * 6 ^ c * ((r + 1) * (r + 1) * (C.length + 1)) := by ring
    _ ≤ 32000 * ((β + 1) * (β + 1)) * 6 ^ β * ((r + 1) * (r + 1) * (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) h5

/-! ## The work areas -/

/-- The cells of one work area: two header words, the two words and `2 sQ` edge words of the
graph `G*`, two lists of `sI` words, and a tank of `21 sI + 4 sQ + 6` words. -/
@[expose] def pwBlk (sI sQ : ℕ) : ℕ := 23 * sI + 6 * sQ + 10

lemma tank_add (h n m : ℕ) : Assn.tank h (n + m) = Assn.tank h n * Assn.tank (h + n) m := by
  unfold Assn.tank
  rw [Assn.free_add', Nat.cast_add, Assn.credits_add]
  simp only [mul_assoc, mul_left_comm]

/-- One work area cut from a tank of `m ≥ 1` areas. Lemma 7.2 gets the header words, the room
for `G*`, two lists and a tank of `tk ≤ 21 sI + 4 sQ + 6` words. The tank of the other `m - 1`
areas follows. -/
lemma pw_carve {b m sI sQ tk : ℕ} (hm : 1 ≤ m) (htk : tk ≤ 21 * sI + 4 * sQ + 6) :
    Assn.tank b (m * pwBlk sI sQ) ≤
      (b ↦ 0) * (b + 1 ↦ 0) * (b + 2 ↦ 0) * (b + 2 + 1 ↦ 0) *
        Assn.list (b + 2 + 2) (List.replicate (sQ + sQ) 0) *
        Assn.list (b + 2 + 2 + (sQ + sQ)) (List.replicate sI 0) *
        Assn.list (b + 2 + 2 + (sQ + sQ) + sI) (List.replicate sI 0) *
        Assn.tank (b + 2 + 2 + (sQ + sQ) + sI + sI) tk *
        Assn.tank (b + pwBlk sI sQ) ((m - 1) * pwBlk sI sQ) * Assn.gc := by
  have e : m * pwBlk sI sQ = 4 + (sQ + sQ) + sI + sI + tk + (21 * sI + 4 * sQ + 6 - tk) +
      (m - 1) * pwBlk sI sQ := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by wr_omega⟩
    simp only [Nat.add_sub_cancel, Nat.succ_mul, pwBlk]
    wr_omega
  rw [e, tank_add, tank_add, tank_add, tank_add, tank_add, tank_add]
  have e2 : b + (4 + (sQ + sQ) + sI + sI + tk + (21 * sI + 4 * sQ + 6 - tk)) = b + pwBlk sI sQ := by
    unfold pwBlk; wr_omega
  rw [e2]
  unfold Assn.tank Assn.free
  rw [show List.replicate 4 0 = [0, 0, 0, 0] from rfl]
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  sep_entail

end DownWL

end MinorDecomp
