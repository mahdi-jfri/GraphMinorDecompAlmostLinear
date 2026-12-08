module

public import MinorDecomp.Lean.SmallLeanRfStep
public import MinorDecomp.Lean.SmallLeanMinMarks
import MinorDecomp.Wram.FastArithHook

/-!
# One turn of the refinement loop of Lemma 15.13

The loop of Korhonen's Lemma 15.13 (`lem:leanalgsmall`) refines the tree
decomposition along a minimal non-`k`-lean-witness `(C₁, C₂, t₁, t₂)` as long as there is one.
Lemma 15.22 (`slFind`) gives the witness as the marks of `R = C₁` and of a set `C`, with
`C₂ = (V(G) \ R) ∪ C`, and the nodes `t₁, t₂` in two cells. The program `slRefine` of this file
does what comes between two searches:

1. it marks `C₂` (`fill`, `slCompl`, `slOr`);
2. it runs one refinement step `rfStep`, which writes the new decomposition into the second pair
   of buffers;
3. it moves the new decomposition into the first pair of buffers (`copy`), and clears every
   other buffer (`fill`), so that the next search and the next step find them as they need.

All buffers have room for `P` nodes. The step needs room for `2|V(T)| + 1` nodes, so the caller
keeps `2|V(T)| + 1 ≤ P`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- A list of `x + z` equal cells is a list of `x` cells followed by a list of `z` cells. -/
lemma assn_list_replicate_split (a x y z v : ℕ) (h : y = x + z) :
    Assn.list a (List.replicate y v) =
      Assn.list a (List.replicate x v) * Assn.list (a + x) (List.replicate z v) := by
  subst h
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-- Two lists of equal cells with the same total length are the same assertion. -/
lemma assn_list_replicate_resplit (a x y x' y' v : ℕ) (h : x + y = x' + y') :
    Assn.list a (List.replicate x v) * Assn.list (a + x) (List.replicate y v) =
      Assn.list a (List.replicate x' v) * Assn.list (a + x') (List.replicate y' v) := by
  rw [← assn_list_replicate_split a x (x + y) y v rfl,
    ← assn_list_replicate_split a x' (x + y) y' v h]

/-- The other direction of `assn_list_replicate_split`. -/
lemma assn_list_replicate_join (a x y z v : ℕ) (h : x + y = z) :
    Assn.list a (List.replicate x v) * Assn.list (a + x) (List.replicate y v) =
      Assn.list a (List.replicate z v) :=
  (assn_list_replicate_split a x z y v h.symm).symm

/-- Clear marks are the marks of the empty set. -/
lemma assn_list_replicate_wsMarks (a n : ℕ) (X : Finset ℕ) :
    Assn.list a (List.replicate (wsMarks n X).length 0) = Assn.list a (wsMarks n ∅) := by
  rw [length_wsMarks, wsMarks_empty]

/-- `slRefine` marks `C₂ = (V(G) \ R) ∪ C`, runs the refinement step `st` (`rfStep`) along
`(R, C₂, t₁, t₂)`, moves the result from `(B, M)` to `(bm, dm)`, and clears the other buffers.
It returns the number of nodes of the result. -/
wram_def slRefine (fl cp cm orr st : ℕ) (bm, dm, n, K, mR, mS, m2, res, kp, od, ps, B, M) {
  z := fl(m2, n, 1)
  z := cm(m2, mR, n)
  z := orr(m2, mS, n)
  t1 := mem[res]
  t2 := mem[res + 1]
  L := st(bm, dm, n, K, t1, t2, mR, m2, kp, od, ps, B, M)
  z := fl(bm, K * n, 0)
  z := fl(dm, K * K, 0)
  z := cp(B, bm, L * n)
  z := cp(M, dm, L * L)
  z := fl(B, L * n, 0)
  z := fl(M, L * L, 0)
  z := fl(kp, K + K + 1, 0)
  z := fl(od, K + K + 1, 0)
  z := fl(ps, K + K + 1, 0)
  z := fl(m2, n, 0)
  z := fl(mR, n, 0)
  z := fl(mS, n, 0)
  return L
}

/-- The spec of `slRefine` on `(x, C, P)`: the witness is `(x.C₁, x.C₂, x.t₁, x.t₂)` with
`x.C₂ = (V(G) \ x.C₁) ∪ C`, and every buffer has room for `P` nodes. Before, `(bm, dm)` holds the
decomposition `x.D` and the other buffers are clear, except the marks of `x.C₁` at `mR`, of `C` at
`mS` and the nodes at `res`. After, `(bm, dm)` holds the refinement `x.out`, and the marks are
clear. -/
def slRefineSpec (w : ℕ) : Spec (RfData × Finset ℕ × ℕ) where
  pre := fun (x, C, P) args => ⨆ (bm : ℕ) (dm : ℕ) (mR : ℕ) (mS : ℕ) (m2 : ℕ) (res : ℕ) (kp : ℕ)
      (od : ℕ) (ps : ℕ) (B : ℕ) (M : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, mR, mS, m2, res, kp, od, ps, B, M] ∧
      RfWords w x.G.n P ∧ x.G.IsSeparation x.C₁ x.C₂ ∧
      x.C₂ = (Finset.range x.G.n \ x.C₁) ∪ C ∧ x.D.k + x.D.k + 1 ≤ P ∧
      B + P * x.G.n < 2 ^ w⌝ *
      Assn.list bm (x.D.slBM x.G.n) *
      Assn.list (bm + x.D.k * x.G.n) (List.replicate ((P - x.D.k) * x.G.n) 0) *
      Assn.list dm x.D.slDM *
      Assn.list (dm + x.D.k * x.D.k) (List.replicate (P * P - x.D.k * x.D.k) 0) *
      Assn.list mR (wsMarks x.G.n x.C₁) * Assn.list mS (wsMarks x.G.n C) *
      Assn.list m2 (wsMarks x.G.n ∅) * Assn.list res [(x.t₁ : ℕ), x.t₂] *
      Assn.list kp (List.replicate P 0) * Assn.list od (List.replicate P 0) *
      Assn.list ps (List.replicate P 0) * Assn.list B (List.replicate (P * x.G.n) 0) *
      Assn.list M (List.replicate (P * P) 0)
  post := fun (x, _, P) args r => ⨆ (bm : ℕ) (dm : ℕ) (mR : ℕ) (mS : ℕ) (m2 : ℕ) (res : ℕ)
      (kp : ℕ) (od : ℕ) (ps : ℕ) (B : ℕ) (M : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, mR, mS, m2, res, kp, od, ps, B, M] ∧ r = x.ord.length⌝ *
      Assn.list bm (x.out.slBM x.G.n) *
      Assn.list (bm + x.ord.length * x.G.n) (List.replicate ((P - x.ord.length) * x.G.n) 0) *
      Assn.list dm x.out.slDM *
      Assn.list (dm + x.ord.length * x.ord.length)
        (List.replicate (P * P - x.ord.length * x.ord.length) 0) *
      Assn.list mR (wsMarks x.G.n ∅) * Assn.list mS (wsMarks x.G.n ∅) *
      Assn.list m2 (wsMarks x.G.n ∅) * Assn.list res [(x.t₁ : ℕ), x.t₂] *
      Assn.list kp (List.replicate P 0) * Assn.list od (List.replicate P 0) *
      Assn.list ps (List.replicate P 0) * Assn.list B (List.replicate (P * x.G.n) 0) *
      Assn.list M (List.replicate (P * P) 0)

/-- The cost of `slRefine` for `n` vertices and `K` nodes: the step, and `O(K (n + K))` for the
marks, the moves and the clearing. -/
def slRefineCost (n K : ℕ) : ℕ :=
  rfStepCost n K + 50 * ((K + K + 1) * (n + K + K + 2)) + 150 * n + 500

set_option maxHeartbeats 1600000 in
theorem slRefine_meets {w : ℕ} {p : Program} {f fl cp cm orr st : ℕ}
    (hp : p.procs[f]? = some (slRefine fl cp cm orr st))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hcm : Meets w p cm ((slComplSpec w).withCost fun x _ => 30 * x.1 + 20))
    (hor : Meets w p orr ((slOrSpec w).withCost fun x _ => 30 * x.1 + 20))
    (hst : Meets w p st ((rfStepSpec w).withCost fun x _ => rfStepCost x.G.n x.D.k)) :
    Meets w p f ((slRefineSpec w).withCost fun x _ => slRefineCost x.1.G.n x.1.D.k) := by
  sep_enter ⟨x, C, P⟩ with hwd hsep hC2 hKP hBw
  have hC1 : x.C₁ ⊆ Finset.range x.G.n := hsep.1 ▸ Finset.subset_union_left
  have hC : C ⊆ Finset.range x.G.n := fun v hv =>
    hsep.1 ▸ Finset.mem_union_right _ (hC2 ▸ Finset.mem_union_right _ hv)
  have hw1 : 1 < 2 ^ w := by have := hwd.2; wr_omega
  have hnw : x.G.n < 2 ^ w := by
    have h1 := hwd.1; unfold SlFits at h1
    have : x.G.n ≤ P * (x.G.n + P + 2) := by
      calc x.G.n ≤ 1 * (x.G.n + P + 2) := by wr_omega
        _ ≤ P * (x.G.n + P + 2) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  subst ht1 ht2
  sep_apply (show Assn.list m2 (wsMarks x.G.n (Finset.range x.G.n \ x.C₁ ∪ C)) =
    Assn.list m2 (wsMarks x.G.n x.C₂) by rw [hC2])
  have hRw : RfWords w x.G.n x.D.k := ⟨by
      have h1 := hwd.1; unfold SlFits at h1 ⊢
      exact lt_of_le_of_lt (Nat.mul_le_mul (by wr_omega) (by wr_omega)) h1, by have := hwd.2; wr_omega⟩
  have hNn : (x.D.k + x.D.k + 1) * x.G.n ≤ P * x.G.n := Nat.mul_le_mul_right _ hKP
  have hNN : (x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) ≤ P * P := Nat.mul_le_mul hKP hKP
  sep_apply (assn_list_replicate_split kp (x.D.k + x.D.k + 1) P (P - (x.D.k + x.D.k + 1)) 0
    (by wr_omega))
  sep_apply (assn_list_replicate_split od (x.D.k + x.D.k + 1) P (P - (x.D.k + x.D.k + 1)) 0
    (by wr_omega))
  sep_apply (assn_list_replicate_split ps (x.D.k + x.D.k + 1) P (P - (x.D.k + x.D.k + 1)) 0
    (by wr_omega))
  sep_apply (assn_list_replicate_split B ((x.D.k + x.D.k + 1) * x.G.n) (P * x.G.n)
    (P * x.G.n - (x.D.k + x.D.k + 1) * x.G.n) 0 (by wr_omega))
  sep_apply (assn_list_replicate_split M ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1)) (P * P)
    (P * P - (x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1)) 0 (by wr_omega))
  have hBN : B + (x.D.k + x.D.k + 1) * x.G.n < 2 ^ w := by wr_omega
  sep_step from x
  subst hL
  have hLN : x.ord.length ≤ x.D.k + x.D.k + 1 := by
    rw [← x.ordPre_full]; exact x.length_ordPre_le _ _
  have hfit := hwd.1
  unfold SlFits at hfit
  have hPn : P * x.G.n < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by wr_omega)) hfit
  have hPP : P * P < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by wr_omega)) hfit
  have hKn : x.D.k * x.G.n < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by wr_omega)) hPn
  have hKK : x.D.k * x.D.k < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul (by wr_omega) (by wr_omega)) hPP
  have hLn : x.ord.length * x.G.n < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by wr_omega)) hPn
  have hLL : x.ord.length * x.ord.length < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul (by wr_omega) (by wr_omega)) hPP
  have hlB : (x.out.slBM x.G.n).length = x.ord.length * x.G.n := by
    rw [TreeDecomp.length_slBM, x.out_k]
  have hlM : x.out.slDM.length = x.ord.length * x.ord.length := by
    rw [TreeDecomp.length_slDM, x.out_k]
  sep_step from ((x.D.slBM x.G.n, 0) : List ℕ × ℕ)
  sep_step from ((x.D.slDM, 0) : List ℕ × ℕ)
  sep_apply (show Assn.list bm (List.replicate (x.D.slBM x.G.n).length 0) *
      Assn.list (bm + x.D.k * x.G.n) (List.replicate ((P - x.D.k) * x.G.n) 0) =
      Assn.list bm (List.replicate (x.ord.length * x.G.n) 0) *
      Assn.list (bm + x.ord.length * x.G.n) (List.replicate ((P - x.ord.length) * x.G.n) 0) by
    rw [TreeDecomp.length_slBM]
    exact assn_list_replicate_resplit _ _ _ _ _ _ (by
      rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_cancel' (by wr_omega),
        Nat.add_sub_cancel' (by wr_omega)]))
  have hKK' : x.D.k * x.D.k ≤ P * P := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hLL' : x.ord.length * x.ord.length ≤ P * P := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  sep_apply (show Assn.list dm (List.replicate x.D.slDM.length 0) *
      Assn.list (dm + x.D.k * x.D.k) (List.replicate (P * P - x.D.k * x.D.k) 0) =
      Assn.list dm (List.replicate (x.ord.length * x.ord.length) 0) *
      Assn.list (dm + x.ord.length * x.ord.length)
        (List.replicate (P * P - x.ord.length * x.ord.length) 0) by
    rw [TreeDecomp.length_slDM]
    exact assn_list_replicate_resplit _ _ _ _ _ _ (by wr_omega))
  sep_step from ((x.out.slBM x.G.n, List.replicate (x.ord.length * x.G.n) 0) :
    List ℕ × List ℕ)
  sep_step from ((x.out.slDM, List.replicate (x.ord.length * x.ord.length) 0) :
    List ℕ × List ℕ)
  sep_step from ((x.out.slBM x.G.n, 0) : List ℕ × ℕ)
  sep_step from ((x.out.slDM, 0) : List ℕ × ℕ)
  have hP : P < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by wr_omega)) hfit
  have hN0 : x.D.k + x.D.k < 2 ^ w := by wr_omega
  have hN1 : x.D.k + x.D.k + 1 < 2 ^ w := by wr_omega
  have hpad : (rfPad x.ord (x.D.k + x.D.k + 1)).length = x.D.k + x.D.k + 1 := length_rfPad hLN
  sep_step from ((x.keptL, 0) : List ℕ × ℕ)
  sep_step from ((rfPad x.ord (x.D.k + x.D.k + 1), 0) : List ℕ × ℕ)
  sep_step from ((rfPos x.ord (x.D.k + x.D.k + 1), 0) : List ℕ × ℕ)
  sep_step from ((wsMarks x.G.n x.C₂, 0) : List ℕ × ℕ)
  sep_step from ((wsMarks x.G.n x.C₁, 0) : List ℕ × ℕ)
  sep_step from ((wsMarks x.G.n C, 0) : List ℕ × ℕ)
  have hLN' : x.ord.length * x.G.n ≤ (x.D.k + x.D.k + 1) * x.G.n :=
    Nat.mul_le_mul_right _ hLN
  have hLN'' : x.ord.length * x.ord.length ≤ (x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) :=
    Nat.mul_le_mul hLN hLN
  sep_apply (show Assn.list B (List.replicate (x.out.slBM x.G.n).length 0) =
    Assn.list B (List.replicate (x.ord.length * x.G.n) 0) by rw [hlB])
  sep_apply (assn_list_replicate_join B (x.ord.length * x.G.n)
    ((x.D.k + x.D.k + 1 - x.ord.length) * x.G.n) ((x.D.k + x.D.k + 1) * x.G.n) 0
    (by rw [← Nat.add_mul, Nat.add_sub_cancel' hLN]))
  sep_apply (assn_list_replicate_join B ((x.D.k + x.D.k + 1) * x.G.n)
    (P * x.G.n - (x.D.k + x.D.k + 1) * x.G.n) (P * x.G.n) 0 (by wr_omega))
  sep_apply (show Assn.list M (List.replicate x.out.slDM.length 0) =
    Assn.list M (List.replicate (x.ord.length * x.ord.length) 0) by rw [hlM])
  sep_apply (assn_list_replicate_join M (x.ord.length * x.ord.length)
    ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) - x.ord.length * x.ord.length)
    ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1)) 0 (by wr_omega))
  sep_apply (assn_list_replicate_join M ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1))
    (P * P - (x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1)) (P * P) 0 (by wr_omega))
  sep_apply (show Assn.list kp (List.replicate x.keptL.length 0) =
    Assn.list kp (List.replicate (x.D.k + x.D.k + 1) 0) by rw [RfData.length_keptL])
  sep_apply (assn_list_replicate_join kp (x.D.k + x.D.k + 1) (P - (x.D.k + x.D.k + 1)) P 0
    (by wr_omega))
  sep_apply (show Assn.list od (List.replicate (rfPad x.ord (x.D.k + x.D.k + 1)).length 0) =
    Assn.list od (List.replicate (x.D.k + x.D.k + 1) 0) by rw [hpad])
  sep_apply (assn_list_replicate_join od (x.D.k + x.D.k + 1) (P - (x.D.k + x.D.k + 1)) P 0
    (by wr_omega))
  sep_apply (show Assn.list ps (List.replicate (rfPos x.ord (x.D.k + x.D.k + 1)).length 0) =
    Assn.list ps (List.replicate (x.D.k + x.D.k + 1) 0) by rw [length_rfPos])
  sep_apply (assn_list_replicate_join ps (x.D.k + x.D.k + 1) (P - (x.D.k + x.D.k + 1)) P 0
    (by wr_omega))
  sep_apply (assn_list_replicate_wsMarks m2 x.G.n x.C₂)
  sep_apply (assn_list_replicate_wsMarks mR x.G.n x.C₁)
  sep_apply (assn_list_replicate_wsMarks mS x.G.n C)
  sep_run
  rw [length_wsMarks, length_wsMarks, length_wsMarks, length_wsMarks, TreeDecomp.length_slBM,
    TreeDecomp.length_slDM, hlB, hlM, RfData.length_keptL, hpad, length_rfPos]
  unfold slRefineCost
  have f1 : (x.ord.length : ℤ) * x.G.n ≤ (2 * x.D.k + 1) * x.G.n := by
    exact_mod_cast (show x.ord.length * x.G.n ≤ (2 * x.D.k + 1) * x.G.n from
      Nat.mul_le_mul_right _ (by wr_omega))
  have f2 : (x.ord.length : ℤ) * x.ord.length ≤ (2 * x.D.k + 1) * (2 * x.D.k + 1) := by
    exact_mod_cast (show x.ord.length * x.ord.length ≤ (2 * x.D.k + 1) * (2 * x.D.k + 1) from
      Nat.mul_le_mul (by wr_omega) (by wr_omega))
  have f3 : (0 : ℤ) ≤ x.D.k * x.G.n := by positivity
  push_cast
  wr_nlinarith

end MinorDecomp
