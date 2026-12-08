module

public import MinorDecomp.Lean.SmallLeanRefine
public import MinorDecomp.Lean.SmallLeanMinMarks
import MinorDecomp.Wram.FastArithHook

/-!
# The bags of the pre-refinement, as a program (Lemma 15.13)

The refinement of Korhonen's Lemma 15.13 (`lem:leanalgsmall`) builds the bags
`bag¹(t) = (bag(t) ∩ C₁) ∪ pull¹(t)` and
`bag²(t)`. Here `pull¹(t)` is the set of the vertices `v ∈ C₁ ∩ C₂` whose nodes all lie strictly
below `t`, when `T` is rooted at `t₂`. In a tree, `y` lies below `t` exactly
when `dist(y, t₂) = dist(y, t) + dist(t, t₂)` (`isDesc_iff_dist`), so a program can test it with
the distance matrix `slDM`.

* `RfData.mem_bag'_iff` states the membership in `bag'` in these terms.
* `rfPull` tests `v ∈ pull(t)`, `rfHalf` tests `v ∈ bag¹(t)`, and `rfMem` tests `v ∈ bag'(i)` for
  a node `i` of the pre-refinement.
* `rfRow` writes the marks of `bag'(i)`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The membership in distances -/

/-- In a tree, `t` lies on the path from `x` to `ρ` exactly when the distances add up. -/
lemma isDesc_iff_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {ρ t x : V} :
    IsDesc T ρ t x ↔ T.dist x ρ = T.dist x t + T.dist t ρ := by
  constructor
  · intro h
    obtain ⟨p, hp, -⟩ := hT.existsUnique_path x ρ
    exact dist_add_of_mem_path hT hp (h p hp)
  · intro h p hp
    exact mem_path_of_dist_add hT h.symm hp

/-- The test of `v ∈ pull(t)` without the condition `v ∈ S`: every node `y` whose bag contains
`v` lies strictly below `t`, for the root `ρ`. -/
def RfPullP (D : TreeDecomp) (t ρ v : ℕ) : Prop :=
  ∀ y < D.k, v ∈ D.bag y → y ≠ t ∧ D.tdist y ρ = D.tdist y t + D.tdist t ρ

/-- The test of `v ∈ (bag(t) ∩ A) ∪ pull(t)`, where `pull(t)` is taken in `A ∩ B`. -/
def RfHalfP (D : TreeDecomp) (A B : Finset ℕ) (t ρ v : ℕ) : Prop :=
  v ∈ A ∧ (v ∈ D.bag t ∨ (v ∈ B ∧ RfPullP D t ρ v))

lemma mem_halfBag_iff {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {A B : Finset ℕ} {ρ t : Fin D.k} {v : ℕ} :
    v ∈ halfBag (D.toAbs hD) A B ρ t ↔ RfHalfP D A B t ρ v := by
  classical
  have key : (∀ y : Fin (D.toAbs hD).k, v ∈ (D.toAbs hD).bag y →
      IsStrictDesc (D.toAbs hD).tree ρ t y) ↔ RfPullP D t ρ v := by
    constructor
    · intro h y hy hv
      obtain ⟨h1, h2⟩ := h ⟨y, hy⟩ hv
      refine ⟨fun e => h2 (Fin.ext e), ?_⟩
      replace h1 := (isDesc_iff_dist (T := D.tree) hD.2.2.1).mp h1
      have e1 := D.tdist_fin ⟨y, hy⟩ ρ
      have e2 := D.tdist_fin ⟨y, hy⟩ t
      have e3 := D.tdist_fin t ρ
      simp only at e1 e2
      rw [e1, e2, e3]
      exact h1
    · intro h y hv
      obtain ⟨h1, h2⟩ := h y y.2 hv
      refine ⟨?_, fun e => h1 (congrArg Fin.val e)⟩
      refine (isDesc_iff_dist (T := D.tree) hD.2.2.1).mpr ?_
      have e1 := D.tdist_fin y ρ
      have e2 := D.tdist_fin y t
      have e3 := D.tdist_fin t ρ
      rw [e1, e2, e3] at h2
      exact h2
  unfold halfBag pullSet RfHalfP
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
  rw [key]
  change (v ∈ D.bag t ∧ v ∈ A) ∨ (v ∈ A ∧ v ∈ B) ∧ RfPullP D t ρ v ↔ _
  tauto

namespace RfData

variable (x : RfData)

/-- **The bags of the pre-refinement in distances.** The node `i < K` has the half bag of `T¹`
at `i` (root `t₂`), the node `K + t` has the half bag of `T²` at `t` (root `t₁`), and the node
`2K` has `S`. -/
lemma mem_bag'_iff (i v : ℕ) : v ∈ x.bag' i ↔
    (i < x.D.k ∧ RfHalfP x.D x.C₁ x.C₂ i x.t₂ v) ∨
    (x.D.k ≤ i ∧ i < x.D.k + x.D.k ∧ RfHalfP x.D x.C₂ x.C₁ (i - x.D.k) x.t₁ v) ∨
    (x.D.k + x.D.k ≤ i ∧ v ∈ x.C₁ ∧ v ∈ x.C₂) := by
  by_cases h1 : i < x.D.k
  · rw [x.bag'_lo h1]
    refine (mem_halfBag_iff x.hD).trans ?_
    simp only [h1, true_and, show ¬ x.D.k ≤ i by wr_omega, false_and, or_false,
      show ¬ x.D.k + x.D.k ≤ i by wr_omega]
  · by_cases h2 : i < x.D.k + x.D.k
    · rw [x.bag'_hi (by wr_omega) h2]
      refine (mem_halfBag_iff x.hD).trans ?_
      simp only [h1, false_and, false_or, show x.D.k ≤ i by wr_omega, h2, true_and,
        show ¬ x.D.k + x.D.k ≤ i by wr_omega, or_false]
    · have e : x.bag' i = x.S := by
        unfold bag'; simp only [h1, h2, ↓reduceDIte]
      rw [e, Finset.mem_inter]
      simp only [h1, false_and, h2, and_false, false_or, show x.D.k + x.D.k ≤ i by wr_omega,
        true_and]

end RfData

/-! ## The programs -/

lemma zero_eq_ite_of_not {p : Prop} {_ : Decidable p} (h : ¬ p) : (0 : ℕ) = if p then 1 else 0 := by
  simp [h]

lemma one_eq_ite_of {p : Prop} {_ : Decidable p} (h : p) : (1 : ℕ) = if p then 1 else 0 := by
  simp [h]

/-- `rfPull` tests `RfPullP D t ρ v` with the marks `slBM` and the distances `slDM`. -/
wram_def rfPull (bm, dm, n, K, t, rho, v) {
  for y in 0 .. K {
    if mem[bm + y * n + v] == 1 {
      if y == t {
        return 0
      }
      if mem[dm + y * K + rho] == mem[dm + y * K + t] + mem[dm + t * K + rho] {
        skip
      } else {
        return 0
      }
    }
  }
  return 1
}

open Classical in
/-- The spec of `rfPull` on `(D, n, t, ρ, v)`. -/
def rfPullSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (D, n, t, ρ, v) args => ⨆ (bm : ℕ) (dm : ℕ),
    ⌜args = [bm, dm, n, D.k, t, ρ, v] ∧ t < D.k ∧ ρ < D.k ∧ v < n ∧ D.tree.IsTree ∧
      SlFits w D.k n⌝ *
      Assn.list bm (D.slBM n) * Assn.list dm D.slDM
  post := fun (D, n, t, ρ, v) args r => ⨆ (bm : ℕ) (dm : ℕ),
    ⌜args = [bm, dm, n, D.k, t, ρ, v] ∧ r = if RfPullP D t ρ v then 1 else 0⌝ *
      Assn.list bm (D.slBM n) * Assn.list dm D.slDM

/-- The invariant of `rfPull`: the nodes before `j` pass the test. -/
def RfPullUpTo (D : TreeDecomp) (t ρ v j : ℕ) : Prop :=
  ∀ y < j, v ∈ D.bag y → y ≠ t ∧ D.tdist y ρ = D.tdist y t + D.tdist t ρ

theorem rfPull_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some rfPull) :
    Meets w p f ((rfPullSpec w).withCost fun x _ => 60 * x.1.k + 20) := by
  sep_enter ⟨D, n, t, ρ, v⟩ with ht hρ hv hT hfit
  have hK : 0 < D.k := by wr_omega
  have hfit' : D.k * n + D.k < 2 ^ w := hfit.mul_n
  have hKK : D.k + D.k < 2 ^ w := by unfold SlFits at hfit; wr_nlinarith
  sep_for fun j => ⟨[bm, dm, n, D.k, t, ρ, v, j], j ≤ D.k ∧ RfPullUpTo D t ρ v j,
    50 * (D.k - j) + 5, [Assn.list bm (D.slBM n), Assn.list dm D.slDM]⟩
  · have hl1 : y * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n hhi hv hl1
    sep_step
    · rw [e1, ite_one_eq_one] at hcond
      sep_step
      · sep_run
        exact zero_eq_ite_of_not fun h => (h y hhi hcond).1 (by assumption)
      · have hl2 : y * D.k + ρ < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
        have hl3 : y * D.k + t < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
        have hl4 : t * D.k + ρ < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
        have e2 := D.getElem_slDM hhi hρ hl2
        have e3 := D.getElem_slDM hhi ht hl3
        have e4 := D.getElem_slDM ht hρ hl4
        have b3 := D.tdist_lt hT y t hK
        have b4 := D.tdist_lt hT t ρ hK
        sep_step
        sep_step
        · rw [e2, e3, e4] at hcond_2
          sep_run
          intro z hz hvz
          rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h | h
          · exact hinv_1 z h hvz
          · subst h
            exact ⟨hcond_1, hcond_2⟩
        · rw [e2, e3, e4] at hcond_2
          sep_run
          exact zero_eq_ite_of_not fun h => hcond_2 (h y hhi hcond).2
    · rw [e1, Ne, ite_one_eq_one] at hcond
      sep_run
      intro z hz hvz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h | h
      · exact hinv_1 z h hvz
      · subst h
        exact absurd hvz hcond
  · sep_run
    exact one_eq_ite_of fun z hz hvz => hinv_1 z hz hvz

/-- `rfHalf` tests `RfHalfP D A B t ρ v`, for the marks of `A` at `mA` and of `B` at `mB`. -/
wram_def rfHalf (pl : ℕ) (bm, dm, n, K, t, rho, mA, mB, v) {
  if mem[mA + v] == 1 {
    if mem[bm + t * n + v] == 1 {
      return 1
    }
    if mem[mB + v] == 1 {
      r := pl(bm, dm, n, K, t, rho, v)
      return r
    }
  }
  return 0
}

open Classical in
/-- The spec of `rfHalf` on `(D, n, A, B, t, ρ, v)`. -/
def rfHalfSpec (w : ℕ) : Spec (TreeDecomp × ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ × ℕ) where
  pre := fun (D, n, A, B, t, ρ, v) args => ⨆ (bm : ℕ) (dm : ℕ) (mA : ℕ) (mB : ℕ),
    ⌜args = [bm, dm, n, D.k, t, ρ, mA, mB, v] ∧ t < D.k ∧ ρ < D.k ∧ v < n ∧ D.tree.IsTree ∧
      SlFits w D.k n⌝ *
      Assn.list bm (D.slBM n) * Assn.list dm D.slDM * Assn.list mA (wsMarks n A) *
      Assn.list mB (wsMarks n B)
  post := fun (D, n, A, B, t, ρ, v) args r => ⨆ (bm : ℕ) (dm : ℕ) (mA : ℕ) (mB : ℕ),
    ⌜args = [bm, dm, n, D.k, t, ρ, mA, mB, v] ∧ r = if RfHalfP D A B t ρ v then 1 else 0⌝ *
      Assn.list bm (D.slBM n) * Assn.list dm D.slDM * Assn.list mA (wsMarks n A) *
      Assn.list mB (wsMarks n B)

theorem rfHalf_meets {w : ℕ} {p : Program} {f pl : ℕ} (hp : p.procs[f]? = some (rfHalf pl))
    (hpl : Meets w p pl ((rfPullSpec w).withCost fun x _ => 60 * x.1.k + 20)) :
    Meets w p f ((rfHalfSpec w).withCost fun x _ => 60 * x.1.k + 80) := by
  sep_enter ⟨D, n, A, B, t, ρ, v⟩ with ht hρ hv hT hfit
  have hfit' : D.k * n + D.k < 2 ^ w := hfit.mul_n
  have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
  have e1 := D.getElem_slBM n ht hv hl1
  have hlA : v < (wsMarks n A).length := by rw [length_wsMarks]; exact hv
  have hlB : v < (wsMarks n B).length := by rw [length_wsMarks]; exact hv
  have eA := getElem_wsMarks (M := A) hlA
  have eB := getElem_wsMarks (M := B) hlB
  sep_step
  · rw [eA, ite_one_eq_one] at hcond
    sep_step
    sep_step
    · rw [e1, ite_one_eq_one] at hcond_1
      sep_run
      exact one_eq_ite_of ⟨hcond, Or.inl hcond_1⟩
    · rw [e1, Ne, ite_one_eq_one] at hcond_1
      sep_step
      sep_step
      · rw [eB, ite_one_eq_one] at hcond_2
        sep_step
        sep_step from ((D, n, t, ρ, v) : TreeDecomp × ℕ × ℕ × ℕ × ℕ)
        sep_run
        have hiff : RfHalfP D A B t ρ v ↔ RfPullP D t ρ v :=
          ⟨fun h => (h.2.resolve_left hcond_1).2, fun h => ⟨hcond, Or.inr ⟨hcond_2, h⟩⟩⟩
        by_cases h : RfPullP D t ρ v
        · simp [hr, h, hiff.mpr h]
        · simp [hr, h, mt hiff.mp h]
      · rw [eB, Ne, ite_one_eq_one] at hcond_2
        sep_run
        exact zero_eq_ite_of_not fun h => hcond_2 (h.2.resolve_left hcond_1).1
  · rw [eA, Ne, ite_one_eq_one] at hcond
    sep_run
    exact zero_eq_ite_of_not fun h => hcond h.1

/-- `rfMem` tests `v ∈ bag'(i)` for a node `i ≤ 2K` of the pre-refinement, for the marks of `C₁`
at `m1` and of `C₂` at `m2`. -/
wram_def rfMem (hf : ℕ) (bm, dm, n, K, t1, t2, m1, m2, i, v) {
  if i < K {
    r := hf(bm, dm, n, K, i, t2, m1, m2, v)
    return r
  }
  if i < K + K {
    j := i - K
    r := hf(bm, dm, n, K, j, t1, m2, m1, v)
    return r
  }
  if mem[m1 + v] == 1 {
    if mem[m2 + v] == 1 {
      return 1
    }
  }
  return 0
}

/-- The size conditions of the programs of the refinement. -/
def RfWords (w n K : ℕ) : Prop := SlFits w K n ∧ 4 * K + 4 < 2 ^ w

open Classical in
/-- The spec of `rfMem` on `(x, i, v)`. -/
def rfMemSpec (w : ℕ) : Spec (RfData × ℕ × ℕ) where
  pre := fun (x, i, v) args => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i, v] ∧ v < x.G.n ∧
      RfWords w x.G.n x.D.k⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂)
  post := fun (x, i, v) args r => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i, v] ∧
      r = if v ∈ x.bag' i then 1 else 0⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂)

theorem rfMem_meets {w : ℕ} {p : Program} {f hf : ℕ} (hp : p.procs[f]? = some (rfMem hf))
    (hhf : Meets w p hf ((rfHalfSpec w).withCost fun x _ => 60 * x.1.k + 80)) :
    Meets w p f ((rfMemSpec w).withCost fun x _ => 60 * x.1.D.k + 120) := by
  sep_enter ⟨x, i, v⟩ with hv hwd
  have hT : x.D.tree.IsTree := x.hD.2.2.1
  have hfit := hwd.1
  have hKK : x.D.k + x.D.k < 2 ^ w := by have := hwd.2; wr_omega
  have h1 := x.t₁.2
  have h2 := x.t₂.2
  sep_step
  · sep_step
    sep_step from ((x.D, x.G.n, x.C₁, x.C₂, i, (x.t₂ : ℕ), v) :
      TreeDecomp × ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ × ℕ)
    sep_run
    have hm := x.mem_bag'_iff i v
    have hm' : v ∈ x.bag' i ↔ RfHalfP x.D x.C₁ x.C₂ i x.t₂ v := by
      rw [hm]; constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> first | exact h | wr_omega
      · intro h; exact Or.inl ⟨hcond, h⟩
    by_cases h : v ∈ x.bag' i
    · simp [hr, h, hm'.mp h]
    · simp [hr, h, mt hm'.mpr h]
  · sep_step
    sep_step
    · sep_step
      sep_step
      sep_step
      sep_step from ((x.D, x.G.n, x.C₂, x.C₁, i - x.D.k, (x.t₁ : ℕ), v) :
        TreeDecomp × ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ × ℕ)
      sep_run
      have hm := x.mem_bag'_iff i v
      have hm' : v ∈ x.bag' i ↔ RfHalfP x.D x.C₂ x.C₁ (i - x.D.k) x.t₁ v := by
        rw [hm]; constructor
        · rintro (⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩) <;> first | exact h | wr_omega
        · intro h; exact Or.inr (Or.inl ⟨by wr_omega, hcond_1, h⟩)
      by_cases h : v ∈ x.bag' i
      · simp [hr, h, hm'.mp h]
      · simp [hr, h, mt hm'.mpr h]
    · have hl1 : v < (wsMarks x.G.n x.C₁).length := by rw [length_wsMarks]; exact hv
      have hl2 : v < (wsMarks x.G.n x.C₂).length := by rw [length_wsMarks]; exact hv
      have e1 := getElem_wsMarks (M := x.C₁) hl1
      have e2 := getElem_wsMarks (M := x.C₂) hl2
      have hm := x.mem_bag'_iff i v
      sep_step
      sep_step
      · rw [e1, ite_one_eq_one] at hcond_2
        sep_step
        · rw [e2, ite_one_eq_one] at hcond_3
          sep_run
        · rw [e2, Ne, ite_one_eq_one] at hcond_3
          sep_run
      · rw [e1, Ne, ite_one_eq_one] at hcond_2
        sep_run

lemma wsMarks_inter_range (n : ℕ) (X : Finset ℕ) : wsMarks n (X ∩ Finset.range n) = wsMarks n X := by
  unfold wsMarks
  refine List.map_congr_left fun v hv => ?_
  have : v ∈ Finset.range n := Finset.mem_range.mpr (List.mem_range.mp hv)
  simp [Finset.mem_inter, this]

/-- `rfRow` writes the marks of `bag'(i)` at `dst`. -/
wram_def rfRow (mm : ℕ) (bm, dm, n, K, t1, t2, m1, m2, i, dst) {
  for v in 0 .. n {
    r := mm(bm, dm, n, K, t1, t2, m1, m2, i, v)
    if r == 1 {
      mem[dst + v] := 1
    }
    r := 0
  }
  return 0
}

/-- The spec of `rfRow` on `(x, i)`. -/
def rfRowSpec (w : ℕ) : Spec (RfData × ℕ) where
  pre := fun (x, i) args => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (dst : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i, dst] ∧ RfWords w x.G.n x.D.k⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list dst (wsMarks x.G.n ∅)
  post := fun (x, i) args _ => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (dst : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i, dst]⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list dst (wsMarks x.G.n (x.bag' i))

theorem rfRow_meets {w : ℕ} {p : Program} {f mm : ℕ} (hp : p.procs[f]? = some (rfRow mm))
    (hmm : Meets w p mm ((rfMemSpec w).withCost fun x _ => 60 * x.1.D.k + 120)) :
    Meets w p f ((rfRowSpec w).withCost fun x _ => x.1.G.n * (60 * x.1.D.k + 200) + 20) := by
  classical
  sep_enter ⟨x, i⟩ with hwd
  sep_apply (show Assn.list dst (wsMarks x.G.n ∅) =
    Assn.list dst (wsMarks x.G.n (x.bag' i ∩ Finset.range 0)) by simp)
  sep_for fun v => ⟨[bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i, dst, v, 0], v ≤ x.G.n,
    (60 * x.D.k + 180) * (x.G.n - v) + 5,
    [Assn.list bm (x.D.slBM x.G.n), Assn.list dm x.D.slDM, Assn.list m1 (wsMarks x.G.n x.C₁),
      Assn.list m2 (wsMarks x.G.n x.C₂),
      Assn.list dst (wsMarks x.G.n (x.bag' i ∩ Finset.range v))]⟩
  · have hxl : v < (wsMarks x.G.n (x.bag' i ∩ Finset.range v)).length := by
      rw [length_wsMarks]; exact hhi
    have h1 : (60 * x.D.k + 180) * (x.G.n - v) = (60 * x.D.k + 180) * (x.G.n - (v + 1)) +
        (60 * x.D.k + 180) := by
      rw [show x.G.n - v = x.G.n - (v + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_step from ((x, i, v) : RfData × ℕ × ℕ)
    rw [inter_range_succ]
    sep_step
    · rw [hr, ite_one_eq_one] at hcond
      sep_step
      sep_run
      rw [ite_eq_left hcond, wsMarks_set_one]
    · rw [hr, Ne, ite_one_eq_one] at hcond
      rw [ite_eq_right hcond]
      sep_run
  · rw [wsMarks_inter_range]
    sep_run

/-- The test of a kept node: `i = 2K`, or `bag'(i)` has a vertex outside `S`. -/
lemma RfData.kept_iff (x : RfData) (hsep : x.G.IsSeparation x.C₁ x.C₂) (i : ℕ) :
    x.Kept i ↔ i = x.D.k + x.D.k ∨ ∃ v < x.G.n, v ∈ x.bag' i ∧ ¬ (v ∈ x.C₁ ∧ v ∈ x.C₂) := by
  unfold RfData.Kept
  refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨_, _, hv, hvS⟩ h => hvS (Finset.mem_inter.mp (h hv))⟩
  obtain ⟨v, hv, hvS⟩ := Finset.not_subset.mp h
  exact ⟨v, Finset.mem_range.mp (x.bag'_subset_range hsep i hv), hv,
    fun h => hvS (Finset.mem_inter.mpr h)⟩

/-- `rfKeep` tests whether the node `i` of the pre-refinement is kept. -/
wram_def rfKeep (mm : ℕ) (bm, dm, n, K, t1, t2, m1, m2, i) {
  if i == K + K {
    return 1
  }
  for v in 0 .. n {
    r := mm(bm, dm, n, K, t1, t2, m1, m2, i, v)
    if r == 1 {
      if mem[m1 + v] == 1 {
        if mem[m2 + v] == 1 {
          skip
        } else {
          return 1
        }
      } else {
        return 1
      }
    }
    r := 0
  }
  return 0
}

open Classical in
/-- The spec of `rfKeep` on `(x, i)`. -/
def rfKeepSpec (w : ℕ) : Spec (RfData × ℕ) where
  pre := fun (x, i) args => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i] ∧ RfWords w x.G.n x.D.k ∧
      x.G.IsSeparation x.C₁ x.C₂⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂)
  post := fun (x, i) args r => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i] ∧ r = if x.Kept i then 1 else 0⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂)

/-- The invariant of `rfKeep`: the vertices before `v` of `bag'(i)` lie in `S`. -/
def RfKeepUpTo (x : RfData) (i v : ℕ) : Prop := ∀ u < v, u ∈ x.bag' i → u ∈ x.C₁ ∧ u ∈ x.C₂

theorem rfKeep_meets {w : ℕ} {p : Program} {f mm : ℕ} (hp : p.procs[f]? = some (rfKeep mm))
    (hmm : Meets w p mm ((rfMemSpec w).withCost fun x _ => 60 * x.1.D.k + 120)) :
    Meets w p f ((rfKeepSpec w).withCost fun x _ => x.1.G.n * (60 * x.1.D.k + 200) + 40) := by
  classical
  sep_enter ⟨x, i⟩ with hwd hsep
  have hKK : x.D.k + x.D.k < 2 ^ w := by have := hwd.2; wr_omega
  have hk := x.kept_iff hsep i
  sep_step
  · sep_run
    exact one_eq_ite_of (hk.mpr (Or.inl hcond))
  · sep_step
    sep_for fun v => ⟨[bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, i, v, 0],
      v ≤ x.G.n ∧ RfKeepUpTo x i v,
      (60 * x.D.k + 180) * (x.G.n - v) + 5,
      [Assn.list bm (x.D.slBM x.G.n), Assn.list dm x.D.slDM, Assn.list m1 (wsMarks x.G.n x.C₁),
        Assn.list m2 (wsMarks x.G.n x.C₂)]⟩
    · have h1 : (60 * x.D.k + 180) * (x.G.n - v) = (60 * x.D.k + 180) * (x.G.n - (v + 1)) +
          (60 * x.D.k + 180) := by
        rw [show x.G.n - v = x.G.n - (v + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
      have hl1 : v < (wsMarks x.G.n x.C₁).length := by rw [length_wsMarks]; exact hhi
      have hl2 : v < (wsMarks x.G.n x.C₂).length := by rw [length_wsMarks]; exact hhi
      have e1 := getElem_wsMarks (M := x.C₁) hl1
      have e2 := getElem_wsMarks (M := x.C₂) hl2
      sep_step from ((x, i, v) : RfData × ℕ × ℕ)
      sep_step
      · rw [hr, ite_one_eq_one] at hcond_1
        sep_step
        · rw [e1, ite_one_eq_one] at hcond_2
          sep_step
          · rw [e2, ite_one_eq_one] at hcond_3
            sep_step
            sep_run
            intro u hu hui
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
            · exact hinv_1 u h hui
            · subst h; exact ⟨hcond_2, hcond_3⟩
          · rw [e2, Ne, ite_one_eq_one] at hcond_3
            have hK : (1 : ℕ) = if x.Kept i then 1 else 0 := one_eq_ite_of (hk.mpr (Or.inr ⟨v, hhi, hcond_1, fun h => hcond_3 h.2⟩))
            have g1 : (1 : ℤ) ≤ ↑x.G.n - ↑v := by wr_omega
            have g2 := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℤ) ≤ 60 * ↑x.D.k + 180)
            sep_run
        · rw [e1, Ne, ite_one_eq_one] at hcond_2
          have hK : (1 : ℕ) = if x.Kept i then 1 else 0 := one_eq_ite_of (hk.mpr (Or.inr ⟨v, hhi, hcond_1, fun h => hcond_2 h.1⟩))
          have g1 : (1 : ℤ) ≤ ↑x.G.n - ↑v := by wr_omega
          have g2 := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℤ) ≤ 60 * ↑x.D.k + 180)
          sep_run
      · rw [hr, Ne, ite_one_eq_one] at hcond_1
        sep_run
        intro u hu hui
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
        · exact hinv_1 u h hui
        · subst h; exact absurd hui hcond_1
    · sep_run
      refine zero_eq_ite_of_not fun h => ?_
      rcases hk.mp h with h | ⟨u, hu, hui, hS⟩
      · exact hcond h
      · exact hS (hinv_1 u hu hui)

end MinorDecomp
