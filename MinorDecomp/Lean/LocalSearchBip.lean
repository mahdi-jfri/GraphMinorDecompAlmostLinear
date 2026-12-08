module

public import MinorDecomp.Lean.LocalSearchPrep
import MinorDecomp.Wram.FastArithHook

/-!
# The cost of Korhonen's Lemma 7.1

Lemma 7.1 (`lem:algffwlpre`): given `A ⊆ E(G)` and `b₁, b₂`, in time
`2^{O(λ(A))} · rank(G)² · |A|`, return a bipartition `(B₁, B₂)` of `A` with `λ(B₁) ≤ b₁` and
`λ(B₂) ≤ b₂`, or conclude that none exists.

The program builds `G*` and the search areas (`lsPrep`), runs the search (`lsBipCore`), and clears
the vertex marks of the store (`hgClearMarks`). The flagged hyperedges of `A` form `B₁` (see
`LsBipOk`). The cost `lsBipCost` of these steps is `3^λ(A)` times a polynomial in `λ(A)`,
`Σ_{e ∈ A} |V(e)|` and `Σ_{e ∈ A} |V(e)|²`, which is `2^{O(λ(A))} · rank(G)² · |A|`
(`lsBipCost_le`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Cost -/

lemma lsSearchCost_mono {n n' m m' β : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    lsSearchCost n m β ≤ lsSearchCost n' m' β := by
  unfold lsSearchCost lsSearchStep lsTryCost
  gcongr

/-- The cost of Lemma 7.1: building `G*` (`lsPrep`), the search (`lsBipCore`) and clearing the
marks (`hgClearMarks`). -/
def lsBipCost (G : HGraph ℕ ℕ) (A : List ℕ) : ℕ :=
  350 * lsCliqWork G A + lsSearchCost (lsSumInc G A) (lsSumSq G A) (G.lam A.toFinset) +
    lsFlagsCost G A + 1500 * lsSumInc G A + 2000

lemma ls_sum_map_le {A : List ℕ} {f : ℕ → ℕ} {c : ℕ} (h : ∀ e ∈ A, f e ≤ c) :
    (A.map f).sum ≤ c * A.length := by
  have := List.sum_le_length_nsmul (A.map f) c (by simpa using h)
  simpa [mul_comm] using this

lemma ls_succ_mul_three_pow_le (β : ℕ) : (β + 1) * 3 ^ β ≤ 6 ^ β := by
  have h2 : β + 1 ≤ 2 ^ β := Nat.lt_two_pow_self
  calc (β + 1) * 3 ^ β ≤ 2 ^ β * 3 ^ β := Nat.mul_le_mul_right _ h2
    _ = 6 ^ β := by rw [← mul_pow]; norm_num

/-- The search cost with `n, m ≤ Q` and `Q ≥ 1` is at most `3000 · 3^β · (β + 1) · Q`. -/
lemma lsSearchCost_le_mul {β Q : ℕ} (hQ : 1 ≤ Q) :
    lsSearchCost Q Q β ≤ 3000 * (3 ^ β * ((β + 1) * Q)) := by
  unfold lsSearchCost lsSearchStep lsTryCost
  wr_set T := 3 ^ β
  wr_set P := (β + 1) * Q
  have hT : 1 ≤ T := Nat.one_le_pow _ _ (by norm_num)
  have hP : β + 1 ≤ P := Nat.le_mul_of_pos_right _ hQ
  have hQP : Q ≤ P := Nat.le_mul_of_pos_left _ (by wr_omega)
  have e1 : (β + 1) * (900 * Q + 250 * Q + 250) = 1150 * P + 250 * (β + 1) := by
    simp only [P]; ring
  have hin : (β + 1) * (900 * Q + 250 * Q + 250) + 600 * Q + 40 * β + 600 + 30 * β + 80 ≤
      2750 * P := by wr_omega
  have hTP : P ≤ T * P := Nat.le_mul_of_pos_left _ hT
  have h1 : T * ((β + 1) * (900 * Q + 250 * Q + 250) + 600 * Q + 40 * β + 600 + 30 * β + 80) ≤
      2750 * (T * P) := by
    calc _ ≤ T * (2750 * P) := Nat.mul_le_mul_left _ hin
      _ = 2750 * (T * P) := by ring
  generalize T * ((β + 1) * (900 * Q + 250 * Q + 250) + 600 * Q + 40 * β + 600 + 30 * β + 80) = X
    at h1 ⊢
  generalize T * P = Y at h1 hTP ⊢
  wr_omega

/-- `lsBipCost` is `2^{O(λ(A))} · rank(G)² · |A|`: when every hyperedge of `A` has at most `r`
vertices, it is at most `8000 · 6^λ(A) · (r + 1)² · (|A| + 1)`. -/
lemma lsBipCost_le (G : HGraph ℕ ℕ) (A : List ℕ) {r : ℕ}
    (hr : ∀ e ∈ A, (G.inc e).card ≤ r) :
    lsBipCost G A ≤ 8000 * 6 ^ G.lam A.toFinset * ((r + 1) * (r + 1) * (A.length + 1)) := by
  unfold lsBipCost
  wr_set β := G.lam A.toFinset
  wr_set Q := (r + 1) * (r + 1) * (A.length + 1)
  have hr1 : 1 ≤ (r + 1) * (r + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQA : (r + 1) * (r + 1) * A.length + 1 ≤ Q := by
    simp only [Q, Nat.mul_succ]; wr_omega
  have hA : A.length ≤ Q := le_trans (Nat.le_mul_of_pos_left _ hr1) (by wr_omega)
  have hrr : r * A.length ≤ (r + 1) * (r + 1) * A.length :=
    Nat.mul_le_mul_right _ (by wr_nlinarith)
  have hcl : lsCliqWork G A ≤ Q := (lsCliqWork_le_rank G A hr).trans hQA
  have hsi : lsSumInc G A ≤ Q := by
    have := ls_sum_map_le (f := fun e => (G.inc e).card) hr
    unfold lsSumInc; wr_omega
  have hsq : lsSumSq G A ≤ Q := by
    have h1 : ∀ e ∈ A, lsSq (G.inc e).card ≤ (r + 1) * (r + 1) := fun e he =>
      Nat.mul_le_mul (by have := hr e he; wr_omega) (by have := hr e he; wr_omega)
    have := ls_sum_map_le h1
    unfold lsSumSq; wr_omega
  have hfl : lsFlagsCost G A ≤ 180 * Q := by
    have h1 : ∀ e ∈ A, 50 * (G.inc e).card + 100 ≤ 50 * r + 100 := fun e he => by
      have := hr e he; wr_omega
    have h2 := ls_sum_map_le h1
    have h3 : (50 * r + 100) * A.length ≤ 100 * ((r + 1) * (r + 1) * A.length) := by
      calc (50 * r + 100) * A.length ≤ (100 * ((r + 1) * (r + 1))) * A.length :=
            Nat.mul_le_mul_right _ (by wr_nlinarith)
        _ = _ := by ring
    unfold lsFlagsCost lsFlagsWork; wr_omega
  have hse := (lsSearchCost_mono (β := β) hsi hsq).trans (lsSearchCost_le_mul hQ)
  have hQT : Q ≤ 3 ^ β * ((β + 1) * Q) :=
    le_trans (Nat.le_mul_of_pos_left _ (by wr_omega)) (Nat.le_mul_of_pos_left _
      (Nat.one_le_pow _ _ (by norm_num)))
  have h6 : 3 ^ β * ((β + 1) * Q) ≤ 6 ^ β * Q := by
    calc 3 ^ β * ((β + 1) * Q) = ((β + 1) * 3 ^ β) * Q := by ring
      _ ≤ 6 ^ β * Q := Nat.mul_le_mul_right _ (ls_succ_mul_three_pow_le β)
  rw [mul_assoc]
  wr_omega

/-! ## The program -/

lemma ls_encode_split (a : ℕ) (H : Graph) :
    Assn.list a H.encode =
      (a ↦ H.n) * (a + 1 ↦ H.m) * Assn.list (a + 2) (H.edges.flatMap fun q => [q.1, q.2]) := by
  simp only [Graph.encode, encPairs, Assn.list_cons, Graph.m, mul_assoc]

lemma length_lsBdNums {vMark bd : List ℕ} {bdLen : ℕ} (h : bdLen ≤ bd.length) :
    (lsBdNums vMark bd bdLen).length = bdLen := by
  simp [lsBdNums]; wr_omega

end MinorDecomp
