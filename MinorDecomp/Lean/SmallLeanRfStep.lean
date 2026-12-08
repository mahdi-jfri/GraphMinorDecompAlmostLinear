module

public import MinorDecomp.Lean.SmallLeanRfDist
import MinorDecomp.Wram.FastArithHook

/-!
# One refinement step, as a program (Lemma 15.13)

This file writes the stored form of the refined decomposition `RfData.out` of Korhonen's
Lemma 15.13: the marks of its bags (`slBM`, by `rfBags`) and its distance
matrix (`slDM`, by `rfDist`).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The marks of the bags of the first `a` nodes of the result. -/
noncomputable def RfData.bagsPre (x : RfData) (a : ℕ) : List ℕ :=
  (List.range a).flatMap fun b => wsMarks x.G.n (x.bag' (x.ord.getD b 0))

lemma RfData.length_bagsPre (x : RfData) (a : ℕ) : (x.bagsPre a).length = a * x.G.n :=
  length_flatMap_range_const _ _ _ fun _ => by simp [wsMarks]

lemma RfData.bagsPre_full (x : RfData) (hsep : x.G.IsSeparation x.C₁ x.C₂) :
    x.bagsPre x.ord.length = x.out.slBM x.G.n := by
  unfold RfData.bagsPre TreeDecomp.slBM
  rw [x.out_k]
  refine List.flatMap_congr fun b hb => ?_
  have hb' := List.mem_range.mp hb
  rw [x.out_bag' hsep hb', List.getD_eq_getElem _ 0 hb']

/-- `rfBags` writes the marks of the bags of the result at `B`, one row for each node of `ord`. -/
wram_def rfBags (row : ℕ) (bm, dm, n, K, t1, t2, m1, m2, od, L, B) {
  for a in 0 .. L {
    i := mem[od + a]
    d := B + a * n
    z := row(bm, dm, n, K, t1, t2, m1, m2, i, d)
    i := 0
    d := 0
    z := 0
  }
  return 0
}

/-- The spec of `rfBags` on `x`. -/
def rfBagsSpec (w : ℕ) : Spec RfData where
  pre := fun x args => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (od : ℕ) (B : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, od, x.ord.length, B] ∧
      RfWords w x.G.n x.D.k ∧ x.G.IsSeparation x.C₁ x.C₂ ∧ B + x.ord.length * x.G.n < 2 ^ w⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)) *
      Assn.list B (List.replicate (x.ord.length * x.G.n) 0)
  post := fun x args _ => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (od : ℕ) (B : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, od, x.ord.length, B]⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)) *
      Assn.list B (x.out.slBM x.G.n)

theorem rfBags_meets {w : ℕ} {p : Program} {f row : ℕ} (hp : p.procs[f]? = some (rfBags row))
    (hrow : Meets w p row ((rfRowSpec w).withCost fun x _ =>
      x.1.G.n * (60 * x.1.D.k + 200) + 20)) :
    Meets w p f ((rfBagsSpec w).withCost fun x _ =>
      x.ord.length * (x.G.n * (60 * x.D.k + 200) + 80) + 20) := by
  sep_enter x with hwd hsep hBw
  have hLN : x.ord.length ≤ x.D.k + x.D.k + 1 := by
    rw [← x.ordPre_full]; exact x.length_ordPre_le _ _
  obtain ⟨W, hW⟩ : ∃ W, x.G.n * (60 * x.D.k + 200) = W := ⟨_, rfl⟩
  rw [hW]
  sep_apply (show Assn.list B (List.replicate (x.ord.length * x.G.n) 0) =
      Assn.list B (x.bagsPre 0) * Assn.list (B + 0 * x.G.n)
        (List.replicate ((x.ord.length - 0) * x.G.n) 0) by
    simp [RfData.bagsPre])
  sep_for fun a => ⟨[bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, od, x.ord.length, B, a,
      0, 0, 0], a ≤ x.ord.length, (W + 70) * (x.ord.length - a) + 10,
    [Assn.list bm (x.D.slBM x.G.n), Assn.list dm x.D.slDM, Assn.list m1 (wsMarks x.G.n x.C₁),
      Assn.list m2 (wsMarks x.G.n x.C₂), Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)),
      Assn.list B (x.bagsPre a),
      Assn.list (B + a * x.G.n) (List.replicate ((x.ord.length - a) * x.G.n) 0)]⟩
  · have ha : a < x.ord.length := hhi
    have hlo' : a < (rfPad x.ord (x.D.k + x.D.k + 1)).length := by
      rw [length_rfPad hLN]; wr_omega
    have eq : (rfPad x.ord (x.D.k + x.D.k + 1))[a] = x.ord[a] := by
      simp [rfPad, List.getElem_append_left ha]
    have hd : B + a * x.G.n < 2 ^ w := by
      have : a * x.G.n ≤ x.ord.length * x.G.n := Nat.mul_le_mul_right _ ha.le
      wr_omega
    have h1 : (W + 70) * (x.ord.length - a) = (W + 70) * (x.ord.length - (a + 1)) + (W + 70) := by
      rw [show x.ord.length - a = x.ord.length - (a + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_apply (show Assn.list (B + a * x.G.n) (List.replicate ((x.ord.length - a) * x.G.n) 0) =
        Assn.list (B + a * x.G.n) (wsMarks x.G.n ∅) *
          Assn.list (B + (a + 1) * x.G.n)
            (List.replicate ((x.ord.length - (a + 1)) * x.G.n) 0) by
      rw [show (x.ord.length - a) * x.G.n = x.G.n + (x.ord.length - (a + 1)) * x.G.n by
          rw [show x.ord.length - a = x.ord.length - (a + 1) + 1 by wr_omega]; ring,
        List.replicate_add, Assn.list_append, wsMarks_empty, List.length_replicate,
        show B + a * x.G.n + x.G.n = B + (a + 1) * x.G.n by ring])
    sep_step
    rw [eq] at hi
    subst hi
    sep_step
    sep_step from ((x, x.ord[a]) : RfData × ℕ)
    sep_apply (show Assn.list B (x.bagsPre a) *
        Assn.list (B + a * x.G.n) (wsMarks x.G.n (x.bag' x.ord[a])) =
        Assn.list B (x.bagsPre (a + 1)) by
      rw [show x.bagsPre (a + 1) = x.bagsPre a ++ wsMarks x.G.n (x.bag' x.ord[a]) by
          simp [RfData.bagsPre, List.range_succ, List.getElem?_eq_getElem ha],
        Assn.list_append, RfData.length_bagsPre])
    sep_step
    sep_run
    rw [hW]; push_cast; ring_nf; wr_omega
  · rw [x.bagsPre_full hsep]
    sep_run

/-! ## One step -/

/-- `rfStep` computes the stored form of the refinement: the marks of the kept nodes at `kp`, the
order `ord` at `od` and the positions at `ps`, then the marks of the bags at `B` and the distance
matrix at `M`. It returns the number of nodes `|ord|`. -/
wram_def rfStep (ka ro bg ds : ℕ) (bm, dm, n, K, t1, t2, m1, m2, kp, od, ps, B, M) {
  z := ka(bm, dm, n, K, t1, t2, m1, m2, kp)
  L := ro(dm, K, t1, t2, kp, od, ps)
  z := bg(bm, dm, n, K, t1, t2, m1, m2, od, L, B)
  z := ds(dm, K, t1, t2, kp, od, ps, L, M)
  return L
}

/-- The spec of `rfStep` on `x`. The buffers have room for `N = 2|V(T)| + 1` nodes; the result
uses the first `|ord|` of them. -/
def rfStepSpec (w : ℕ) : Spec RfData where
  pre := fun x args => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ) (B : ℕ)
      (M : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, kp, od, ps, B, M] ∧
      RfWords w x.G.n x.D.k ∧ x.G.IsSeparation x.C₁ x.C₂ ∧
      B + (x.D.k + x.D.k + 1) * x.G.n < 2 ^ w⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list kp (List.replicate (x.D.k + x.D.k + 1) 0) *
      Assn.list od (List.replicate (x.D.k + x.D.k + 1) 0) *
      Assn.list ps (List.replicate (x.D.k + x.D.k + 1) 0) *
      Assn.list B (List.replicate ((x.D.k + x.D.k + 1) * x.G.n) 0) *
      Assn.list M (List.replicate ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1)) 0)
  post := fun x args r => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ)
      (B : ℕ) (M : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, kp, od, ps, B, M] ∧ r = x.ord.length⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list kp x.keptL *
      Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)) *
      Assn.list ps (rfPos x.ord (x.D.k + x.D.k + 1)) *
      Assn.list B (x.out.slBM x.G.n) *
      Assn.list (B + x.ord.length * x.G.n)
        (List.replicate ((x.D.k + x.D.k + 1 - x.ord.length) * x.G.n) 0) *
      Assn.list M x.out.slDM *
      Assn.list (M + x.ord.length * x.ord.length)
        (List.replicate ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) - x.ord.length * x.ord.length) 0)

/-- The cost of one refinement step, for `n` vertices and `K` nodes: `O(K² n)`. -/
def rfStepCost (n K : ℕ) : ℕ :=
  2 * ((K + K + 1) * (n * (60 * K + 200) + 80)) + (K + 1) * (120 * (K + K + 1) + 70) +
    (K + K + 1) * (370 * (K + K + 1) + 160) + 200

theorem rfStep_meets {w : ℕ} {p : Program} {f ka ro bg ds : ℕ}
    (hp : p.procs[f]? = some (rfStep ka ro bg ds))
    (hka : Meets w p ka ((rfKeptAllSpec w).withCost fun x _ =>
      (x.D.k + x.D.k + 1) * (x.G.n * (60 * x.D.k + 200) + 80) + 30))
    (hro : Meets w p ro ((rfOrdSpec w).withCost fun x _ =>
      (x.D.k + 1) * (120 * (x.D.k + x.D.k + 1) + 70) + 30))
    (hbg : Meets w p bg ((rfBagsSpec w).withCost fun x _ =>
      x.ord.length * (x.G.n * (60 * x.D.k + 200) + 80) + 20))
    (hds : Meets w p ds ((rfDistSpec w).withCost fun x _ => rfDistCost x.D.k x.ord.length)) :
    Meets w p f ((rfStepSpec w).withCost fun x _ => rfStepCost x.G.n x.D.k) := by
  sep_enter x with hwd hsep hBw
  have hLN : x.ord.length ≤ x.D.k + x.D.k + 1 := by
    rw [← x.ordPre_full]; exact x.length_ordPre_le _ _
  have hb1 : x.ord.length * (x.G.n * (60 * x.D.k + 200) + 80) ≤
      (x.D.k + x.D.k + 1) * (x.G.n * (60 * x.D.k + 200) + 80) := Nat.mul_le_mul_right _ hLN
  have hb2 : rfDistCost x.D.k x.ord.length ≤
      (x.D.k + x.D.k + 1) * (370 * (x.D.k + x.D.k + 1) + 160) + 30 := by
    unfold rfDistCost
    have : x.ord.length * (320 * (x.D.k + x.D.k + 1) + 50 * x.ord.length + 160) ≤
        (x.D.k + x.D.k + 1) * (320 * (x.D.k + x.D.k + 1) + 50 * (x.D.k + x.D.k + 1) + 160) :=
      Nat.mul_le_mul hLN (by wr_omega)
    wr_nlinarith
  have hBL : B + x.ord.length * x.G.n < 2 ^ w := by
    have : x.ord.length * x.G.n ≤ (x.D.k + x.D.k + 1) * x.G.n := Nat.mul_le_mul_right _ hLN
    wr_omega
  obtain ⟨A1, hA1⟩ : ∃ A, (x.D.k + x.D.k + 1) * (x.G.n * (60 * x.D.k + 200) + 80) = A :=
    ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, (x.D.k + 1) * (120 * (x.D.k + x.D.k + 1) + 70) = A := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ A, (x.D.k + x.D.k + 1) * (370 * (x.D.k + x.D.k + 1) + 160) = A :=
    ⟨_, rfl⟩
  unfold rfStepCost
  rw [hA1, hA2, hA5]
  sep_step from x
  sep_step from x
  subst hL
  sep_apply (show Assn.list B (List.replicate ((x.D.k + x.D.k + 1) * x.G.n) 0) =
      Assn.list B (List.replicate (x.ord.length * x.G.n) 0) *
        Assn.list (B + x.ord.length * x.G.n)
          (List.replicate ((x.D.k + x.D.k + 1 - x.ord.length) * x.G.n) 0) by
    conv_lhs => rw [show (x.D.k + x.D.k + 1) * x.G.n = x.ord.length * x.G.n +
      (x.D.k + x.D.k + 1 - x.ord.length) * x.G.n by rw [← Nat.add_mul, Nat.add_sub_cancel' hLN]]
    rw [List.replicate_add, Assn.list_append, List.length_replicate])
  have hMM : x.ord.length * x.ord.length ≤ (x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) :=
    Nat.mul_le_mul hLN hLN
  sep_apply (show Assn.list M (List.replicate ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1)) 0) =
      Assn.list M (List.replicate (x.ord.length * x.ord.length) 0) *
        Assn.list (M + x.ord.length * x.ord.length)
          (List.replicate ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) -
            x.ord.length * x.ord.length) 0) by
    conv_lhs => rw [show (x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) = x.ord.length * x.ord.length +
      ((x.D.k + x.D.k + 1) * (x.D.k + x.D.k + 1) - x.ord.length * x.ord.length) by wr_omega]
    rw [List.replicate_add, Assn.list_append, List.length_replicate])
  sep_step from x
  sep_step from x
  sep_run

end MinorDecomp
