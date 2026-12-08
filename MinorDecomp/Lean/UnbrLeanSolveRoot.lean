module

public import MinorDecomp.Lean.UnbrLeanSolveBag
import MinorDecomp.Wram.FastArithHook

/-!
# The node of a leaf decomposition that holds the adhesion

In Main Lemma 4.9 the decomposition `Dᵢ` of a leaf is attached to the root at a node `rᵢ` whose bag
holds the adhesion `A = bag(xᵢ) ∩ bag(t)`. The adhesion is a clique of the leaf graph, so some bag
holds it (`TreeDecomp.IsTreeDecomposition.exists_bag_containing_clique`). `mlRootTest` tests one
node, and `mlRootOf` returns the last node that passes the test. The cost is `O(|V(T)| n)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Test whether `bag(t)` holds every marked vertex. -/
wram_def mlRootTest (bm, n, t, am) {
  ok := 1
  for v in 0 .. n {
    if mem[am + v] == 1 {
      if mem[bm + t * n + v] == 0 {
        ok := 0
      }
    }
  }
  return ok
}

/-- The vertices of `A` below `v` lie in `bag(t)`. -/
def mlGoodTo (D : TreeDecomp) (A : Finset ℕ) (t v : ℕ) : Prop := ∀ u < v, u ∈ A → u ∈ D.bag t

instance (D : TreeDecomp) (A : Finset ℕ) (t v : ℕ) : Decidable (mlGoodTo D A t v) := by
  unfold mlGoodTo; infer_instance

lemma mlGoodTo_succ (D : TreeDecomp) (A : Finset ℕ) (t v : ℕ) :
    mlGoodTo D A t (v + 1) ↔ mlGoodTo D A t v ∧ (v ∈ A → v ∈ D.bag t) := by
  unfold mlGoodTo
  constructor
  · intro h; exact ⟨fun u hu => h u (by wr_omega), h v (by wr_omega)⟩
  · rintro ⟨h, hv⟩ u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · exact h u hu
    · exact hv

/-- The spec of `mlRootTest` on `(D, n, t, A)`: the result is `1` when `bag(t)` holds the vertices
of `A` below `n`, and `0` otherwise. -/
def mlRootTestSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × Finset ℕ) where
  pre := fun (D, n, t, A) args => ⨆ (bm : ℕ) (am : ℕ),
    ⌜args = [bm, n, t, am] ∧ t < D.k ∧ D.k * n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list am (wsMarks n A)
  post := fun (D, n, t, A) args r => ⨆ (bm : ℕ) (am : ℕ),
    ⌜args = [bm, n, t, am] ∧ r = if mlGoodTo D A t n then 1 else 0⌝ *
      Assn.list bm (D.slBM n) * Assn.list am (wsMarks n A)

theorem mlRootTest_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlRootTest) :
    Meets w p f ((mlRootTestSpec w).withCost fun x _ => 40 * x.2.1 + 30) := by
  sep_enter ⟨D, n, t, A⟩ with ht hw hw1
  sep_step
  sep_for fun v => ⟨[bm, n, t, am, if mlGoodTo D A t v then 1 else 0, v], v ≤ n,
    30 * (n - v) + 10, [Assn.list bm (D.slBM n), Assn.list am (wsMarks n A)]⟩
  · have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hhi hl1
    have hal : v < (wsMarks n A).length := by rw [length_wsMarks]; exact hhi
    have ea : (wsMarks n A)[v] = if v ∈ A then 1 else 0 := by simp [wsMarks]
    have hc : 30 * (n - v) = 30 * (n - (v + 1)) + 30 := by wr_omega
    sep_step
    · rw [ea] at hcond
      have hvA : v ∈ A := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      sep_step
      · rw [e1] at hcond_1
        have hvt : v ∉ D.bag t := by
          intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond_1; exact absurd hcond_1 (by norm_num)
        have hng : ¬ mlGoodTo D A t (v + 1) := by
          rw [mlGoodTo_succ]; exact fun h => hvt (h.2 hvA)
        sep_step
      · rw [e1] at hcond_1
        have hvt : v ∈ D.bag t := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact hcond_1 rfl
        have hiff : mlGoodTo D A t (v + 1) ↔ mlGoodTo D A t v := by
          rw [mlGoodTo_succ]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ => hvt⟩⟩
        sep_run
    · rw [ea] at hcond
      have hvA : v ∉ A := by
        intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond; exact hcond rfl
      have hiff : mlGoodTo D A t (v + 1) ↔ mlGoodTo D A t v := by
        rw [mlGoodTo_succ]; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hvA⟩⟩
      sep_run
  · sep_step

/-! ## The last good node -/

/-- The last node `t' < t` whose bag holds `A` (below `n`), or `0` when there is none. -/
def mlLastGood (D : TreeDecomp) (A : Finset ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if mlGoodTo D A t n then t else mlLastGood D A n t

lemma mlLastGood_lt (D : TreeDecomp) (A : Finset ℕ) (n : ℕ) :
    ∀ t, 0 < t → mlLastGood D A n t < t
  | 0, h => absurd h (lt_irrefl 0)
  | t + 1, _ => by
    simp only [mlLastGood]
    split_ifs
    · wr_omega
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [mlLastGood]
      · have := mlLastGood_lt D A n t ht; wr_omega

lemma mlLastGood_good (D : TreeDecomp) (A : Finset ℕ) (n : ℕ) :
    ∀ t, (∃ t' < t, mlGoodTo D A t' n) → mlGoodTo D A (mlLastGood D A n t) n
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | t + 1, ⟨t', ht', hg⟩ => by
    simp only [mlLastGood]
    split_ifs with h
    · exact h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
      · exact mlLastGood_good D A n t ⟨t', ht', hg⟩
      · exact absurd hg h

/-- Return the last node whose bag holds every marked vertex. -/
wram_def mlRootOf (rt : ℕ) (bm, n, K, am) {
  r := 0
  for t in 0 .. K {
    c := rt(bm, n, t, am)
    if c == 1 {
      r := t
    }
    c := 0
  }
  return r
}

/-- The spec of `mlRootOf` on `(D, n, A)`: when some bag holds `A`, the result is a node whose bag
holds `A`. -/
def mlRootOfSpec (w : ℕ) : Spec (TreeDecomp × ℕ × Finset ℕ) where
  pre := fun (D, n, A) args => ⨆ (bm : ℕ) (am : ℕ),
    ⌜args = [bm, n, D.k, am] ∧ D.k * n < 2 ^ w ∧ D.k < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list am (wsMarks n A)
  post := fun (D, n, A) args r => ⨆ (bm : ℕ) (am : ℕ),
    ⌜args = [bm, n, D.k, am] ∧ r = mlLastGood D A n D.k⌝ *
      Assn.list bm (D.slBM n) * Assn.list am (wsMarks n A)

theorem mlRootOf_meets {w : ℕ} {p : Program} {f rt : ℕ} (hp : p.procs[f]? = some (mlRootOf rt))
    (hrt : Meets w p rt ((mlRootTestSpec w).withCost fun x _ => 40 * x.2.1 + 30)) :
    Meets w p f ((mlRootOfSpec w).withCost fun x _ => x.1.k * (40 * x.2.1 + 60) + 30) := by
  sep_enter ⟨D, n, A⟩ with hw hwk hw1
  sep_step
  sep_for fun t => ⟨[bm, n, D.k, am, mlLastGood D A n t, t, 0], t ≤ D.k,
    (40 * n + 50) * (D.k - t) + 10, [Assn.list bm (D.slBM n), Assn.list am (wsMarks n A)]⟩
  · have hc : (40 * n + 50) * (D.k - t) = (40 * n + 50) * (D.k - (t + 1)) + (40 * n + 50) := by
      rw [show D.k - t = D.k - (t + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_step from ((D, n, t, A) : TreeDecomp × ℕ × ℕ × Finset ℕ)
    subst hc_1
    sep_step
    · have hg : mlGoodTo D A t n := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      have he : mlLastGood D A n (t + 1) = t := by simp [mlLastGood, hg]
      sep_step
      sep_step
      all_goals first | rw [he] | wr_omega
    · have hg : ¬ mlGoodTo D A t n := by
        intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond; exact hcond rfl
      have he : mlLastGood D A n (t + 1) = mlLastGood D A n t := by simp [mlLastGood, hg]
      rw [he]
      sep_step
      sep_step
      all_goals wr_omega
  · sep_step

end MinorDecomp
