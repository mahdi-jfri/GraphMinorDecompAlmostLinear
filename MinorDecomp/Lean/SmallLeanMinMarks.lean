module

public import MinorDecomp.Lean.SmallLeanLeaf
public import MinorDecomp.Lean.SmallLeanWit
public import MinorDecomp.Flow.Corollaries
import MinorDecomp.Wram.FastArithHook

/-!
# The separation through a cut (for Lemma 15.22)

To make a witness `(A, B, t₁, t₂)` minimal, Korhonen's Lemma 15.22
(`lem:smallleanfindminiwitness`) takes a separator `S` of minimum weight
between `Y₁ = bag(t₁) ∩ A` and `Y₂ = bag(t₂) ∩ B`, and then "the separation `(A', B')` with
`Y₁ ⊆ A'`, `Y₂ ⊆ B'` and `A' ∩ B' = S`". We find it with
one more flow test, in `G - S` and with `k = 1`: as `S` separates `Y₁` from `Y₂`, there is no path,
so the test returns the side `R` that its last search reached. Then `A' = R ∪ S` and
`B' = V(G) \ R` (`slSepThrough_of_answer`).

This file has this argument and the small programs that make the marks:

* `slAnd` marks `bag(t) ∩ M`, and `slAndB` marks `bag(t) ∩ ((V(G) \ R) ∪ S)`;
* `slOr` adds the marks of one set to those of another;
* `slCompl` marks `V(G) \ C`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The separation through a cut -/

/-- `(R, (V(G) \ R) ∪ C)` is a separation through `C` with `Y₁` on its first side and `Y₂` on its
second side. -/
def SlSepThrough (G : Graph) (Y₁ Y₂ C R : Finset ℕ) : Prop :=
  G.IsSeparation R ((Finset.range G.n \ R) ∪ C) ∧ R ∩ ((Finset.range G.n \ R) ∪ C) = C ∧
    Y₁ ⊆ R ∧ Y₂ ⊆ (Finset.range G.n \ R) ∪ C

/-- The flow test in `G - C` between `Y₁` and `Y₂` with `k = 1`, when `C` separates `Y₁` from
`Y₂`: no path avoids `C`, so the answer is `1 :: encList [] ++ encList A` with the reachable side
`A`, and `(A ∪ C, V(G) \ A)` is a separation through `C`. -/
lemma slSepThrough_of_answer {G : Graph} {Y₁ Y₂ C : Finset ℕ}
    (hY₁ : Y₁ ⊆ Finset.range G.n) (hY₂ : Y₂ ⊆ Finset.range G.n) (hC : G.IsSeparator Y₁ Y₂ C)
    {out : List ℕ}
    (h : Flow.IsDisjointPathsAnswer G (Flow.markSet (wsMarks G.n (Finset.range G.n \ C)))
      (Flow.markSet (wsMarks G.n Y₁)) (Flow.markSet (wsMarks G.n Y₂)) 1 out) :
    ∃ A : List ℕ, out = 1 :: encList [] ++ encList A ∧ (∀ u ∈ A, u < G.n) ∧
      SlSepThrough G Y₁ Y₂ C (A.toFinset ∪ C) := by
  rw [markSet_wsMarks Finset.sdiff_subset, markSet_wsMarks hY₁, markSet_wsMarks hY₂] at h
  rcases Flow.isDisjointPathsAnswer_menger_in h with
    ⟨-, -, -, ⟨P, hPV, -⟩, -⟩ | ⟨S, A, -, -, hSlt, -, -, hR, hout⟩
  · exfalso
    obtain ⟨w, hw, hwC⟩ := hC.2 _ (P 0).start_mem _ (P 0).finish_mem (P 0).walk (P 0).isPath
    exact (Finset.mem_sdiff.mp (hPV 0 w hw)).2 hwC
  have hS : S = [] := by
    rw [Nat.lt_one_iff, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at hSlt
    exact hSlt
  subst hS
  obtain ⟨-, hAV, hY₁A, hY₂A, hno⟩ := hR
  have hAV' : ∀ u ∈ A, u ∈ Finset.range G.n \ C := fun u hu =>
    Finset.mem_coe.mp (hAV (by simpa using hu))
  have hCn := hC.1
  refine ⟨A, hout, fun u hu => Finset.mem_range.mp (Finset.mem_sdiff.mp (hAV' u hu)).1, ?_, ?_,
    ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · rintro ((hx | hx) | ⟨hx, -⟩ | hx)
        · exact (Finset.mem_sdiff.mp (hAV' x hx)).1
        · exact hCn hx
        · exact hx
        · exact hCn hx
      · intro hx
        by_cases h1 : x ∈ A
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : x ∈ C
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl ⟨hx, by tauto⟩)
    · intro u hu v hv
      simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, not_or, not_and,
        not_not] at hu hv
      have huA : u ∈ A := by
        rcases hu.1 with h1 | h1
        · exact h1
        · exact absurd h1 hu.2.2
      have hvn : v ∈ Finset.range G.n := by
        rcases hv.1 with ⟨h1, -⟩ | h1
        · exact h1
        · exact hCn h1
      refine hno u ?_ v ?_
      · simpa using huA
      · simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, List.coe_toFinset,
          Set.mem_ofPred_eq]
        exact ⟨⟨hvn, hv.2.2⟩, hv.2.1⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨hx, ⟨-, h⟩ | h⟩
      · exact absurd hx h
      · exact h
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  · intro y hy
    by_cases hyC : y ∈ C
    · exact Finset.mem_union_right _ hyC
    · refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      have : y ∈ ((Finset.range G.n \ C : Finset ℕ) : Set ℕ) ∩ (Y₁ : Set ℕ) :=
        ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hY₁ hy, hyC⟩), hy⟩
      simpa using hY₁A this
  · intro y hy
    by_cases hyC : y ∈ C
    · exact Finset.mem_union_right _ hyC
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hY₂ hy, ?_⟩)
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      refine ⟨fun hyA => ?_, hyC⟩
      have := hY₂A y (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hY₂ hy, hyC⟩)) hy
        (by simpa using hyA)
      simp at this

/-! ## Marks of a part of a bag -/

lemma inter_range_succ (P : Finset ℕ) (v : ℕ) :
    P ∩ Finset.range (v + 1) =
      if v ∈ P then insert v (P ∩ Finset.range v) else P ∩ Finset.range v := by
  rw [Finset.range_add_one]
  split_ifs with h
  · exact Finset.inter_insert_of_mem h
  · exact Finset.inter_insert_of_notMem h

lemma ite_one_eq_one {p : Prop} [Decidable p] : ((if p then 1 else 0 : ℕ) = 1) ↔ p := by
  split_ifs with h <;> simp [h]

/-- `slAnd` marks `bag(t) ∩ M` at `dst`, for the marks of `M` at `src`. -/
wram_def slAnd (bm, n, t, src, dst) {
  for v in 0 .. n {
    if mem[bm + t * n + v] == 1 {
      if mem[src + v] == 1 {
        mem[dst + v] := 1
      }
    }
  }
  return 0
}

/-- The spec of `slAnd` on `(D, n, t, M)`. -/
def slAndSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × Finset ℕ) where
  pre := fun (D, n, t, M) args => ⨆ (bm : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [bm, n, t, src, dst] ∧ t < D.k ∧ D.bag t ⊆ Finset.range n ∧ D.k * n < 2 ^ w ∧
      1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list src (wsMarks n M) * Assn.list dst (wsMarks n ∅)
  post := fun (D, n, t, M) args _ => ⨆ (bm : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [bm, n, t, src, dst]⌝ *
      Assn.list bm (D.slBM n) * Assn.list src (wsMarks n M) *
      Assn.list dst (wsMarks n (D.bag t ∩ M))

theorem slAnd_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slAnd) :
    Meets w p f ((slAndSpec w).withCost fun x _ => 40 * x.2.1 + 20) := by
  sep_enter ⟨D, n, t, M⟩ with ht hbt hw hw1
  sep_apply (show Assn.list dst (wsMarks n ∅) =
    Assn.list dst (wsMarks n (D.bag t ∩ M ∩ Finset.range 0)) by simp)
  sep_for fun v => ⟨[bm, n, t, src, dst, v], v ≤ n, 30 * (n - v) + 5,
    [Assn.list bm (D.slBM n), Assn.list src (wsMarks n M),
      Assn.list dst (wsMarks n (D.bag t ∩ M ∩ Finset.range v))]⟩
  · have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hhi hl1
    have hxl : v < (wsMarks n (D.bag t ∩ M ∩ Finset.range v)).length := by
      rw [length_wsMarks]; exact hhi
    have hsl : v < (wsMarks n M).length := by rw [length_wsMarks]; exact hhi
    have e2 := getElem_wsMarks (M := M) hsl
    rw [inter_range_succ]
    sep_step
    · rw [e1, ite_one_eq_one] at hcond
      sep_step
      · rw [e2, ite_one_eq_one] at hcond_1
        sep_step
        rw [ite_eq_left (Finset.mem_inter.mpr ⟨hcond, hcond_1⟩), wsMarks_set_one]
      · rw [e2, Ne, ite_one_eq_one] at hcond_1
        rw [ite_eq_right (fun h => hcond_1 (Finset.mem_inter.mp h).2)]
        sep_run
    · rw [e1, Ne, ite_one_eq_one] at hcond
      rw [ite_eq_right (fun h => hcond (Finset.mem_inter.mp h).1)]
      sep_run
  · rw [Finset.inter_eq_left.mpr (Finset.inter_subset_left.trans hbt)]
    sep_run

/-- `slAndB` marks `bag(t) ∩ ((V(G) \ R) ∪ S)` at `dst`, for the marks of `R` at `mR` and of `S`
at `mS`. -/
wram_def slAndB (bm, n, t, mR, mS, dst) {
  for v in 0 .. n {
    if mem[bm + t * n + v] == 1 {
      if mem[mR + v] == 1 {
        if mem[mS + v] == 1 {
          mem[dst + v] := 1
        }
      } else {
        mem[dst + v] := 1
      }
    }
  }
  return 0
}

/-- The spec of `slAndB` on `(D, n, t, R, S)`. -/
def slAndBSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (D, n, t, R, S) args => ⨆ (bm : ℕ) (mR : ℕ) (mS : ℕ) (dst : ℕ),
    ⌜args = [bm, n, t, mR, mS, dst] ∧ t < D.k ∧ D.bag t ⊆ Finset.range n ∧ D.k * n < 2 ^ w ∧
      1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list mR (wsMarks n R) * Assn.list mS (wsMarks n S) *
      Assn.list dst (wsMarks n ∅)
  post := fun (D, n, t, R, S) args _ => ⨆ (bm : ℕ) (mR : ℕ) (mS : ℕ) (dst : ℕ),
    ⌜args = [bm, n, t, mR, mS, dst]⌝ *
      Assn.list bm (D.slBM n) * Assn.list mR (wsMarks n R) * Assn.list mS (wsMarks n S) *
      Assn.list dst (wsMarks n (D.bag t ∩ ((Finset.range n \ R) ∪ S)))

theorem slAndB_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slAndB) :
    Meets w p f ((slAndBSpec w).withCost fun x _ => 50 * x.2.1 + 20) := by
  sep_enter ⟨D, n, t, R, S⟩ with ht hbt hw hw1
  sep_apply (show Assn.list dst (wsMarks n ∅) =
    Assn.list dst (wsMarks n (D.bag t ∩ ((Finset.range n \ R) ∪ S) ∩ Finset.range 0)) by simp)
  sep_for fun v => ⟨[bm, n, t, mR, mS, dst, v], v ≤ n, 40 * (n - v) + 5,
    [Assn.list bm (D.slBM n), Assn.list mR (wsMarks n R), Assn.list mS (wsMarks n S),
      Assn.list dst (wsMarks n (D.bag t ∩ ((Finset.range n \ R) ∪ S) ∩ Finset.range v))]⟩
  · have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hhi hl1
    have hxl : v < (wsMarks n (D.bag t ∩ ((Finset.range n \ R) ∪ S) ∩ Finset.range v)).length := by
      rw [length_wsMarks]; exact hhi
    have hRl : v < (wsMarks n R).length := by rw [length_wsMarks]; exact hhi
    have hSl : v < (wsMarks n S).length := by rw [length_wsMarks]; exact hhi
    have eR := getElem_wsMarks (M := R) hRl
    have eS := getElem_wsMarks (M := S) hSl
    have hvn : v ∈ Finset.range n := Finset.mem_range.mpr hhi
    rw [inter_range_succ]
    sep_step
    · rw [e1, ite_one_eq_one] at hcond
      sep_step
      · rw [eR, ite_one_eq_one] at hcond_1
        sep_step
        · rw [eS, ite_one_eq_one] at hcond_2
          sep_step
          rw [ite_eq_left (Finset.mem_inter.mpr ⟨hcond, Finset.mem_union_right _ hcond_2⟩),
            wsMarks_set_one]
        · rw [eS, Ne, ite_one_eq_one] at hcond_2
          rw [ite_eq_right (by simp [hcond_1, hcond_2])]
          sep_run
      · rw [eR, Ne, ite_one_eq_one] at hcond_1
        sep_step
        rw [ite_eq_left (Finset.mem_inter.mpr ⟨hcond, Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hvn, hcond_1⟩)⟩), wsMarks_set_one]
    · rw [e1, Ne, ite_one_eq_one] at hcond
      rw [ite_eq_right (fun h => hcond (Finset.mem_inter.mp h).1)]
      sep_run
  · rw [Finset.inter_eq_left.mpr (Finset.inter_subset_left.trans hbt)]
    sep_run

/-! ## Union and complement of marks -/

/-- `slOr` adds the marks at `src` to those at `dst`. -/
wram_def slOr (dst, src, n) {
  for v in 0 .. n {
    if mem[src + v] == 1 {
      mem[dst + v] := 1
    }
  }
  return 0
}

/-- The spec of `slOr` on `(n, X, Y)`. -/
def slOrSpec (w : ℕ) : Spec (ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, X, Y) args => ⨆ (dst : ℕ) (src : ℕ),
    ⌜args = [dst, src, n] ∧ Y ⊆ Finset.range n ∧ n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list dst (wsMarks n X) * Assn.list src (wsMarks n Y)
  post := fun (n, X, Y) args _ => ⨆ (dst : ℕ) (src : ℕ),
    ⌜args = [dst, src, n]⌝ *
      Assn.list dst (wsMarks n (X ∪ Y)) * Assn.list src (wsMarks n Y)

theorem slOr_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slOr) :
    Meets w p f ((slOrSpec w).withCost fun x _ => 30 * x.1 + 20) := by
  sep_enter ⟨n, X, Y⟩ with hY hnw hw1
  sep_apply (show Assn.list dst (wsMarks n X) =
    Assn.list dst (wsMarks n (X ∪ (Y ∩ Finset.range 0))) by simp)
  sep_for fun v => ⟨[dst, src, n, v], v ≤ n, 20 * (n - v) + 5,
    [Assn.list dst (wsMarks n (X ∪ (Y ∩ Finset.range v))), Assn.list src (wsMarks n Y)]⟩
  · have hxl : v < (wsMarks n (X ∪ (Y ∩ Finset.range v))).length := by
      rw [length_wsMarks]; exact hhi
    have hsl : v < (wsMarks n Y).length := by rw [length_wsMarks]; exact hhi
    have e2 := getElem_wsMarks (M := Y) hsl
    rw [inter_range_succ]
    sep_step
    · rw [e2, ite_one_eq_one] at hcond
      sep_step
      rw [ite_eq_left hcond, wsMarks_set_one, Finset.union_insert]
    · rw [e2, Ne, ite_one_eq_one] at hcond
      rw [ite_eq_right hcond]
      sep_run
  · rw [Finset.inter_eq_left.mpr hY]
    sep_run

lemma wsMarks_range_eq (n : ℕ) : wsMarks n (Finset.range n) = List.replicate n 1 := by
  apply List.ext_getElem (by simp [length_wsMarks])
  intro v h1 h2
  rw [getElem_wsMarks h1, List.getElem_replicate, ite_eq_left (Finset.mem_range.mpr (by
    rw [length_wsMarks] at h1; exact h1))]

/-- `slCompl` turns the marks of `V(G)` at `mV` into those of `V(G) \ C`, for the marks of `C` at
`src`. -/
wram_def slCompl (mV, src, n) {
  for v in 0 .. n {
    if mem[src + v] == 1 {
      mem[mV + v] := 0
    }
  }
  return 0
}

/-- The spec of `slCompl` on `(n, C)`. -/
def slComplSpec (w : ℕ) : Spec (ℕ × Finset ℕ) where
  pre := fun (n, C) args => ⨆ (mV : ℕ) (src : ℕ),
    ⌜args = [mV, src, n] ∧ C ⊆ Finset.range n ∧ n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list mV (List.replicate n 1) * Assn.list src (wsMarks n C)
  post := fun (n, C) args _ => ⨆ (mV : ℕ) (src : ℕ),
    ⌜args = [mV, src, n]⌝ *
      Assn.list mV (wsMarks n (Finset.range n \ C)) * Assn.list src (wsMarks n C)

theorem slCompl_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slCompl) :
    Meets w p f ((slComplSpec w).withCost fun x _ => 30 * x.1 + 20) := by
  sep_enter ⟨n, C⟩ with hC hnw hw1
  sep_apply (show Assn.list mV (List.replicate n 1) =
    Assn.list mV (wsMarks n (Finset.range n \ (C ∩ Finset.range 0))) by
      simp [wsMarks_range_eq])
  sep_for fun v => ⟨[mV, src, n, v], v ≤ n, 20 * (n - v) + 5,
    [Assn.list mV (wsMarks n (Finset.range n \ (C ∩ Finset.range v))),
      Assn.list src (wsMarks n C)]⟩
  · have hxl : v < (wsMarks n (Finset.range n \ (C ∩ Finset.range v))).length := by
      rw [length_wsMarks]; exact hhi
    have hsl : v < (wsMarks n C).length := by rw [length_wsMarks]; exact hhi
    have e2 := getElem_wsMarks (M := C) hsl
    rw [inter_range_succ]
    sep_step
    · rw [e2, ite_one_eq_one] at hcond
      sep_step
      rw [ite_eq_left hcond, wsMarks_set_zero, Finset.sdiff_insert]
    · rw [e2, Ne, ite_one_eq_one] at hcond
      rw [ite_eq_right hcond]
      sep_run
  · rw [Finset.inter_eq_left.mpr hC]
    sep_run

end MinorDecomp
