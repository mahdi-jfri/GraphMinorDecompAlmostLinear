module

public import MinorDecomp.Lean.SmallLeanMinMarks
public import MinorDecomp.Lean.SmallLeanWts
public import MinorDecomp.Lean.SmallLeanSmall
public import MinorDecomp.Flow.WeightedCutMod
import MinorDecomp.Wram.FastArithHook

/-!
# Minimalizing the witness (Lemma 15.22)

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`), "Minimalizing the
witness": from a non-`k`-lean-witness `(A, B, t₁, t₂)` whose nodes are at the least distance,
compute a separator `S` of minimum weight `w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)` between
`Y₁ = bag(t₁) ∩ A` and `Y₂ = bag(t₂) ∩ B`, and the separation `(A', B')` with `Y₁ ⊆ A'`,
`Y₂ ⊆ B'` and `A' ∩ B' = S`. Then `(A', B', t₁, t₂)` is a minimal witness
(`isMinNonLeanWitness_of_minWeight`).

The witness comes as the marks of `R = A` and of `S₀ = A ∩ B`, with `B = (V(G) \ R) ∪ S₀`, as the
tests of the bags give it. `slMin` runs these steps:

1. `slAnd` and `slAndB`: the marks of `Y₁` and `Y₂`;
2. `slWts`: the weights;
3. `wcCut`: the cut `C` of minimum weight, then the work area is cleared;
4. `slCompl` and `disjointPaths` with `k = 1` in `G - C`: the reachable side `A_side`
   (`slSepThrough_of_answer`);
5. `slSide` and `slOr`: the marks of `R' = A_side ∪ C` and of `C`, and then the scratch arrays are
   cleared.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The work area -/

/-- After `wcCut`, the used part of the work area and the rest form a block of the whole size. -/
lemma slBlock_tank (h u T : ℕ) (hu : u ≤ T) :
    Assn.block h u * Assn.tank (h + u) (T - u) ≤ Assn.block h T * $ ((T - u : ℕ) : ℤ) := by
  unfold Assn.tank
  have e : T = u + (T - u) := by wr_omega
  calc Assn.block h u * (Assn.free (h + u) (T - u) * $ ((T - u : ℕ) : ℤ))
      = (Assn.block h u * Assn.free (h + u) (T - u)) * $ ((T - u : ℕ) : ℤ) := by
        rw [mul_assoc]
    _ ≤ (Assn.block h u * Assn.block (h + u) (T - u)) * $ ((T - u : ℕ) : ℤ) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)) le_rfl
    _ = Assn.block h T * $ ((T - u : ℕ) : ℤ) := by
        rw [← Assn.block_add, ← e]

/-- Two tanks side by side form one tank. -/
lemma slTank_join (h a b : ℕ) :
    Assn.tank h a * Assn.tank (h + a) b = Assn.tank h (a + b) := by
  unfold Assn.tank
  rw [Assn.free_add', Nat.cast_add, Assn.credits_add]
  ac_rfl

/-! ## The weights -/

/-- The weights that `slWts` writes, one for each vertex. -/
noncomputable def TreeDecomp.slWl (D : TreeDecomp) (n t₁ t₂ : ℕ) : List ℕ :=
  (List.range n).map (D.slWt n t₁ t₂)

/-- At a vertex, the weight of `wcCut` is the weight `w` of Lemma 15.22. -/
lemma wcW_slWl {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) (t₁ t₂ : Fin D.k)
    {v : ℕ} (hvn : v < G.n) : Flow.wcW (D.slWl G.n t₁ t₂) v = D.slWeight G t₁ t₂ v := by
  unfold Flow.wcW TreeDecomp.slWl
  rw [List.getD_eq_getElem _ _ (by simpa using hvn), List.getElem_map, List.getElem_range]
  exact D.slWt_eq hD t₁ t₂ hvn

/-- On a set of vertices, the weights of `wcCut` are the weights `w` of Lemma 15.22. -/
lemma sum_wcW_slWl {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) (t₁ t₂ : Fin D.k)
    {C : Finset ℕ} (hC : C ⊆ Finset.range G.n) :
    ∑ v ∈ C, Flow.wcW (D.slWl G.n t₁ t₂) v = ∑ v ∈ C, D.slWeight G t₁ t₂ v :=
  Finset.sum_congr rfl fun _ hv => wcW_slWl hD t₁ t₂ (Finset.mem_range.mp (hC hv))

/-- A bound `|V(T)| · n · (n + 1)` on the total weight `∑_v w(v)`, for every pair of nodes. -/
def slCutN (n K : ℕ) : ℕ := K * n * (n + 1)

lemma wcOff_slWl_le {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (t₁ t₂ : Fin D.k) : Flow.wcOff (Flow.wcW (D.slWl G.n t₁ t₂)) G.n ≤ slCutN G.n D.k := by
  unfold Flow.wcOff slCutN
  calc ∑ u ∈ Finset.range G.n, Flow.wcW (D.slWl G.n t₁ t₂) u
      ≤ ∑ _u ∈ Finset.range G.n, (D.k * G.n + D.k) := Finset.sum_le_sum fun u hu => by
        rw [wcW_slWl hD t₁ t₂ (Finset.mem_range.mp hu)]
        unfold TreeDecomp.slWeight
        have := D.vDist_lt_k hD.2.2.1 t₁ t₂ u
        wr_omega
    _ = D.k * G.n * (G.n + 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- The size of the work area of `slMin`, for every pair of nodes (`slMinSpace_ge`). -/
def slMinSpace (n m K : ℕ) : ℕ :=
  6 * (m * (slCutN n K * slCutN n K) + slCutN n K * slCutN n K) + 19 * slCutN n K + 16 * n + 20

/-- The work area `slMinSpace` is enough for `wcCut` and for `disjointPaths`, at every pair of
nodes. -/
lemma slMinSpace_ge {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (t₁ t₂ : Fin D.k) :
    Flow.wcSpace G (D.slWl G.n t₁ t₂) ≤ slMinSpace G.n G.m D.k ∧
      Flow.flowSpace G.n ≤ slMinSpace G.n G.m D.k := by
  have hN := wcOff_slWl_le hD t₁ t₂
  unfold Flow.wcSpace Flow.wcM Flow.flowSpace slMinSpace
  generalize Flow.wcOff (Flow.wcW (D.slWl G.n t₁ t₂)) G.n = N at *
  generalize slCutN G.n D.k = N₀ at *
  have h2 := Nat.mul_le_mul hN hN
  have h3 := Nat.mul_le_mul_left G.m h2
  constructor <;> wr_omega

/-- The cost of `wcCut` does not depend on its arguments in memory. -/
lemma wcCutCost_args (x : Flow.WcCutArg) (a b : List ℕ) : Flow.wcCutCost x a = Flow.wcCutCost x b :=
  rfl

/-! ## The program -/

/-- `slMin` makes the witness `(R, (V(G) \ R) ∪ S)` at `t₁, t₂` minimal. -/
wram_def slMin (an anb wt cut fi cm fl sd orr : ℕ)
    (bm, dm, n, K, t1, t2, ge, wa, mR, mS, mA, mB, out, mV, io, ib, ie, h, T) {
  x := an(bm, n, t1, mR, mA)
  x := anb(bm, n, t2, mR, mS, mB)
  x := wt(bm, dm, wa, n, K, t1, t2)
  x := cut(ge, wa, mA, mB, out, h)
  x := fi(h, T, 0)
  x := cm(mV, out, n)
  x := fl(io, ib, ie, n, mA, mB, mV, 1, h)
  x := fi(mR, n, 0)
  x := fi(mS, n, 0)
  x := sd(h, mR, mS)
  x := orr(mR, out, n)
  x := orr(mS, out, n)
  x := fi(h, 14 * n + 5, 0)
  x := fi(out, n, 0)
  x := fi(mA, n, 0)
  x := fi(mB, n, 0)
  x := fi(wa, n, 0)
  x := fi(mV, n, 1)
  return 0
}

/-- The argument of `slMin`: the graph, the stored decomposition, the two nodes, the witness
`(R, (V(G) \ R) ∪ S)`, and the size `T` of the work area. -/
structure SlMinArg where
  G : Graph
  D : TreeDecomp
  t₁ : Fin D.k
  t₂ : Fin D.k
  R : Finset ℕ
  S : Finset ℕ
  T : ℕ

/-- The first set `bag(t₁) ∩ R` of the cut. -/
def SlMinArg.Y₁ (x : SlMinArg) : Finset ℕ := x.D.bag x.t₁ ∩ x.R

/-- The second set `bag(t₂) ∩ ((V(G) \ R) ∪ S)` of the cut. -/
def SlMinArg.Y₂ (x : SlMinArg) : Finset ℕ :=
  x.D.bag x.t₂ ∩ ((Finset.range x.G.n \ x.R) ∪ x.S)

/-- The outcome of `slMin`: `C` is a separator of minimum weight between `Y₁` and `Y₂`, and
`(R', (V(G) \ R') ∪ C)` is a separation through `C` with `Y₁` and `Y₂` on its two sides. -/
def SlMinOut (G : Graph) (D : TreeDecomp) (t₁ t₂ : Fin D.k) (Y₁ Y₂ R' C : Finset ℕ) : Prop :=
  G.IsSeparator Y₁ Y₂ C ∧
    (∀ C', G.IsSeparator Y₁ Y₂ C' →
      ∑ v ∈ C, D.slWeight G t₁ t₂ v ≤ ∑ v ∈ C', D.slWeight G t₁ t₂ v) ∧
    SlSepThrough G Y₁ Y₂ C R'

/-- The spec of `slMin`. The work area at `h` has `T` cells, enough for `wcCut` and for
`disjointPaths`. -/
def slMinSpec (w : ℕ) : Spec SlMinArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (ge : ℕ) (wa : ℕ) (mR : ℕ) (mS : ℕ) (mA : ℕ) (mB : ℕ)
      (out : ℕ) (mV : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, ge, wa, mR, mS, mA, mB, out, mV, io, ib, ie, h,
        x.T] ∧
      x.G.IsValid ∧ x.D.IsTreeDecomposition x.G ∧ SlFits w x.D.k x.G.n ∧
      Flow.wcSpace x.G (x.D.slWl x.G.n x.t₁ x.t₂) ≤ x.T ∧ Flow.flowSpace x.G.n ≤ x.T ∧
      h + x.T < 2 ^ w ∧ 15 < 2 ^ w⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list ge x.G.encode *
      Assn.list wa (List.replicate x.G.n 0) * Assn.list mR (wsMarks x.G.n x.R) *
      Assn.list mS (wsMarks x.G.n x.S) * Assn.list mA (wsMarks x.G.n ∅) *
      Assn.list mB (wsMarks x.G.n ∅) * Assn.list out (List.replicate x.G.n 0) *
      Assn.list mV (List.replicate x.G.n 1) * Wram.incAssn io ib ie x.G * Assn.tank h x.T
  post x args r := ⨆ (bm : ℕ) (dm : ℕ) (ge : ℕ) (wa : ℕ) (mR : ℕ) (mS : ℕ) (mA : ℕ) (mB : ℕ)
      (out : ℕ) (mV : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (R' : Finset ℕ) (C : Finset ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, ge, wa, mR, mS, mA, mB, out, mV, io, ib, ie, h,
        x.T] ∧ r = 0 ∧
      SlMinOut x.G x.D x.t₁ x.t₂ x.Y₁ x.Y₂ R' C⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list ge x.G.encode *
      Assn.list wa (List.replicate x.G.n 0) * Assn.list mR (wsMarks x.G.n R') *
      Assn.list mS (wsMarks x.G.n C) * Assn.list mA (wsMarks x.G.n ∅) *
      Assn.list mB (wsMarks x.G.n ∅) * Assn.list out (List.replicate x.G.n 0) *
      Assn.list mV (List.replicate x.G.n 1) * Wram.incAssn io ib ie x.G * Assn.tank h x.T

/-- The cost of `slMin`: the cut, the weights, one flow test with `k = 1`, `15 T` to clear the
work area, and `O(n)` more. -/
noncomputable def slMinCost (x : SlMinArg) : ℕ :=
  Flow.wcCutCost ⟨x.G, x.D.slWl x.G.n x.t₁ x.t₂, x.Y₁, x.Y₂, x.T⟩ [] +
    slWtsCost x.D.k x.G.n + 15 * x.T + Flow.disjointPathsCost x.G.n x.G.m 1 +
    700 * x.G.n + 1200

/-- The cost of `slMin` is polynomial in `n`, `m` and `|V(T)|`, for the work area `slMinSpace`. -/
def slMinBound (n m K : ℕ) : ℕ :=
  1500 * (slCutN n K + 1) * (slCutN n K + m * (slCutN n K * slCutN n K) + m + n + 1) +
    slWtsCost K n + 15 * slMinSpace n m K + Flow.disjointPathsCost n m 1 + 700 * n + 1200

lemma slMinCost_le {x : SlMinArg} (hG : x.G.IsValid) (hD : x.D.IsTreeDecomposition x.G)
    (hT : x.T = slMinSpace x.G.n x.G.m x.D.k) : slMinCost x ≤ slMinBound x.G.n x.G.m x.D.k := by
  have hc := Flow.wcCutCost_le ⟨x.G, x.D.slWl x.G.n x.t₁ x.t₂, x.Y₁, x.Y₂, x.T⟩ [] hG
  have hN := wcOff_slWl_le hD x.t₁ x.t₂
  have hE := Flow.length_wcEdges_le hG (x.D.slWl x.G.n x.t₁ x.t₂)
  have key : Flow.wcCutCost ⟨x.G, x.D.slWl x.G.n x.t₁ x.t₂, x.Y₁, x.Y₂, x.T⟩ [] ≤
      1500 * (slCutN x.G.n x.D.k + 1) * (slCutN x.G.n x.D.k +
        x.G.m * (slCutN x.G.n x.D.k * slCutN x.G.n x.D.k) + x.G.m + x.G.n + 1) := by
    refine le_trans hc ?_
    simp only
    generalize Flow.wcOff (Flow.wcW (x.D.slWl x.G.n x.t₁ x.t₂)) x.G.n = N at *
    generalize (Flow.wcEdges x.G (Flow.wcW (x.D.slWl x.G.n x.t₁ x.t₂))).length = m' at *
    generalize slCutN x.G.n x.D.k = N₀ at *
    have h2 := Nat.mul_le_mul hN hN
    have h3 := Nat.mul_le_mul_left x.G.m h2
    have h4 : N + m' + x.G.m + x.G.n + 1 ≤ N₀ + x.G.m * (N₀ * N₀) + x.G.m + x.G.n + 1 := by
      wr_omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 1500 (Nat.add_le_add_right hN 1)) h4
  unfold slMinCost slMinBound
  rw [← hT]
  wr_linarith

set_option maxHeartbeats 1600000 in
theorem slMin_meets {w : ℕ} {p : Program} {f an anb wt cut fi cm fl sd orr : ℕ}
    (hp : p.procs[f]? = some (slMin an anb wt cut fi cm fl sd orr))
    (han : Meets w p an ((slAndSpec w).withCost fun x _ => 40 * x.2.1 + 20))
    (hanb : Meets w p anb ((slAndBSpec w).withCost fun x _ => 50 * x.2.1 + 20))
    (hwt : Meets w p wt ((slWtsSpec w).withCost fun x _ => slWtsCost x.D.k x.n))
    (hcut : Meets w p cut ((Flow.wcCutSpec w).withCost Flow.wcCutCost))
    (hfi : Meets w p fi ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcm : Meets w p cm ((slComplSpec w).withCost fun x _ => 30 * x.1 + 20))
    (hfl : Meets w p fl ((Flow.disjointPathsSpec w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k))
    (hsd : Meets w p sd ((slSideSpec w).withCost fun x _ =>
      20 * x.2.1.length + 20 * x.2.2.length + 80))
    (horr : Meets w p orr ((slOrSpec w).withCost fun x _ => 30 * x.1 + 20)) :
    Meets w p f ((slMinSpec w).withCost fun x _ => slMinCost x) := by
  sep_enter ⟨G, D, t₁, t₂, R, S, T⟩ with hG hD hfit hwc hfs hhT hw15
  have hw : 1 < 2 ^ w := by wr_omega
  have hT : D.tree.IsTree := hD.2.2.1
  have hKn := hfit.mul_n
  have hk : 1 ≤ D.k := by have := t₁.2; wr_omega
  have hKn' : D.k * G.n < 2 ^ w := by wr_omega
  have hnw : G.n < 2 ^ w := by wr_nlinarith
  have hb₁ := TreeDecomp.bag_subset_range hD t₁
  have hb₂ := TreeDecomp.bag_subset_range hD t₂
  have hY₁ : D.bag t₁ ∩ R ⊆ Finset.range G.n := Finset.inter_subset_left.trans hb₁
  have hY₂ : D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S) ⊆ Finset.range G.n :=
    Finset.inter_subset_left.trans hb₂
  sep_step from (D, G.n, (t₁ : ℕ), R)
  sep_step from (D, G.n, (t₂ : ℕ), R, S)
  sep_step from (SlWtArg.mk D G.n t₁ t₂ 0 0 0)
  have hwl : (D.slWl G.n t₁ t₂).length = G.n := by simp [TreeDecomp.slWl]
  sep_step from (⟨G, D.slWl G.n t₁ t₂, D.bag t₁ ∩ R, D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S),
    T⟩ : Flow.WcCutArg)
  have huT : u ≤ T := le_trans h_2 hwc
  have hCmin : ∀ C', G.IsSeparator (D.bag t₁ ∩ R) (D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S)) C' →
      ∑ v ∈ C, D.slWeight G t₁ t₂ v ≤ ∑ v ∈ C', D.slWeight G t₁ t₂ v := fun C' hC' => by
    rw [← sum_wcW_slWl hD t₁ t₂ h_3, ← sum_wcW_slWl hD t₁ t₂ hC'.1]
    exact h_5 C' hC'
  sep_apply (slBlock_tank h u T huT)
  sep_apply (show Assn.block h T = ⨆ L : List ℕ, ⌜L.length = T⌝ * Assn.list h L from rfl)
  have hL : L.length = T := by assumption
  sep_step from (L, 0)
  sep_apply (show Assn.list h (List.replicate L.length 0) = Assn.list h (List.replicate T 0) by
    rw [hL])
  sep_apply (free_le_tank h T)
  sep_step from (G.n, C)
  sep_apply (show Assn.tank h T = Assn.tank h (Flow.flowSpace G.n + (T - Flow.flowSpace G.n)) by
    congr 1; wr_omega)
  sep_step from (⟨G, wsMarks G.n (D.bag t₁ ∩ R), wsMarks G.n (D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S)),
    wsMarks G.n (Finset.range G.n \ C), 1, T - Flow.flowSpace G.n⟩ : Flow.FlowInput)
  obtain ⟨A, hout, hAn, hsep⟩ := slSepThrough_of_answer hY₁ hY₂ h_4 h_9
  subst hout
  have hAl : A.length + 3 ≤ 3 * G.n + 3 := by
    have := h_8; simp [encList] at this; wr_omega
  have hfs' : Flow.flowSpace G.n = 14 * G.n + 5 := rfl
  have eR : List.replicate (wsMarks G.n R).length 0 = wsMarks G.n ∅ := by
    simp [wsMarks_empty, length_wsMarks]
  have eS : List.replicate (wsMarks G.n S).length 0 = wsMarks G.n ∅ := by
    simp [wsMarks_empty, length_wsMarks]
  sep_step from (wsMarks G.n R, 0)
  rw [eR]
  sep_step from (wsMarks G.n S, 0)
  rw [eS]
  have hnil : ∀ u ∈ ([] : List ℕ), u < G.n := by simp
  sep_step from (G.n, ([] : List ℕ), A)
  rw [List.toFinset_nil]
  sep_step from (G.n, A.toFinset, C)
  sep_step from (G.n, (∅ : Finset ℕ), C)
  rw [Finset.empty_union]
  have hle : (1 :: encList [] ++ encList A).length ≤ Flow.flowSpace G.n := by
    simp [encList, Flow.flowSpace]; wr_omega
  sep_apply (slBlock_join h (Flow.flowSpace G.n) hle)
  sep_apply (show Assn.block h (Flow.flowSpace G.n) =
    ⨆ L : List ℕ, ⌜L.length = Flow.flowSpace G.n⌝ * Assn.list h L from rfl)
  have hL' : L_1.length = 14 * G.n + 5 := by rwa [← hfs']
  sep_step from (L_1, 0)
  sep_apply (show Assn.list h (List.replicate L_1.length 0) =
    Assn.list h (List.replicate (Flow.flowSpace G.n) 0) by rw [hL', hfs'])
  sep_apply (free_le_tank h (Flow.flowSpace G.n))
  sep_apply (slTank_join h (Flow.flowSpace G.n) (T - Flow.flowSpace G.n))
  sep_apply (show Assn.tank h (Flow.flowSpace G.n + (T - Flow.flowSpace G.n)) = Assn.tank h T by
    congr 1; wr_omega)
  have e1 : List.replicate (wsMarks G.n C).length 0 = List.replicate G.n 0 := by
    simp [length_wsMarks]
  have e2 : List.replicate (wsMarks G.n (D.bag t₁ ∩ R)).length 0 = wsMarks G.n ∅ := by
    simp [wsMarks_empty, length_wsMarks]
  have e3 : List.replicate (wsMarks G.n (D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S))).length 0 =
      wsMarks G.n ∅ := by
    simp [wsMarks_empty, length_wsMarks]
  have e4 : List.replicate (D.slWl G.n t₁ t₂).length 0 = List.replicate G.n 0 := by rw [hwl]
  have e5 : List.replicate (wsMarks G.n (Finset.range G.n \ C)).length 1 =
      List.replicate G.n 1 := by
    simp [length_wsMarks]
  sep_step from (wsMarks G.n C, 0)
  rw [e1]
  sep_step from (wsMarks G.n (D.bag t₁ ∩ R), 0)
  rw [e2]
  sep_step from (wsMarks G.n (D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S)), 0)
  rw [e3]
  sep_step from (D.slWl G.n t₁ t₂, 0)
  rw [e4]
  sep_step from (wsMarks G.n (Finset.range G.n \ C), 1)
  rw [e5]
  sep_run
  · rw [wcCutCost_args _ [ge, wa, mA, mB, out, h] []]
    simp only [slMinCost, SlMinArg.Y₁, SlMinArg.Y₂, length_wsMarks, List.length_nil, hL,
      Nat.cast_sub huT]
    push_cast
    wr_omega
  · exact ⟨h_4, hCmin, hsep⟩

/-! ## The minimal witness -/

/-- **Korhonen, Lemma 15.22, the last step**: when the witness
`(R, (V(G) \ R) ∪ S, t₁, t₂)` has its nodes at the least distance, the outcome of `slMin` is a
minimal non-`k`-lean-witness `(R', (V(G) \ R') ∪ C, t₁, t₂)`, by
`isMinNonLeanWitness_of_minWeight`. -/
theorem isMinNonLeanWitness_of_slMinOut {G : Graph} (hG : G.IsValid) {k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {R S : Finset ℕ} {t₁ t₂ : Fin D.k}
    (hw : D.IsNonLeanWitness G k R ((Finset.range G.n \ R) ∪ S) t₁ t₂)
    (hdist : ∀ A' B' (x y : Fin D.k), D.IsNonLeanWitness G k A' B' x y →
      D.tree.dist t₁ t₂ ≤ D.tree.dist x y)
    {R' C : Finset ℕ}
    (h : SlMinOut G D t₁ t₂ (D.bag t₁ ∩ R) (D.bag t₂ ∩ ((Finset.range G.n \ R) ∪ S)) R' C) :
    D.IsMinNonLeanWitness G k R' ((Finset.range G.n \ R') ∪ C) t₁ t₂ := by
  obtain ⟨hC, hmin, hsep, hRC, h₁, h₂⟩ := h
  exact TreeDecomp.isMinNonLeanWitness_of_minWeight hG hD hw hdist hC hmin hsep h₁ h₂ hRC

end MinorDecomp
