module

public import MinorDecomp.Lean.SmallLeanLoopRef
public import MinorDecomp.Lean.SmallLeanFind
import MinorDecomp.Wram.FastArithHook

/-!
# One round of the loop of Lemma 15.13

One round of the loop of Korhonen's Lemma 15.13 (`lem:leanalgsmall`) runs the
search of Lemma 15.22 (`slFind`) on the current tree decomposition `𝒯`. If the search finds a
minimal non-`k`-lean-witness, the round refines `𝒯` along it (`slRefine`). The round is the program
`slStep`. It returns `0` when `𝒯` has no non-`k`-lean-witness, and otherwise the number of nodes
of the refinement `𝒯'`. By `refine_step_td`, `𝒯'` is a tree decomposition with adhesions of size
`< k` and with a smaller potential `Φ(𝒯') < Φ(𝒯)` (`SlStepOut`).

The buffers have room for `P` nodes. The search needs a work area of `slMinSpace n m |V(T)|`
cells, which `slStep` takes from a work area of `slMinSpace n m P` cells, and it computes the
size of this area for the call.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Bounds that grow with the number of nodes -/

lemma SlFits.mono {w K K' n : ℕ} (h : SlFits w K' n) (hK : K ≤ K') : SlFits w K n :=
  lt_of_le_of_lt (Nat.mul_le_mul hK (by wr_omega)) h

lemma SlWords.mono {w n K K' s k h : ℕ} (hw : SlWords w n K' s k h) (hK : K ≤ K') :
    SlWords w n K s k h :=
  ⟨hw.1.mono hK, hw.2⟩

lemma slCutN_mono {n K K' : ℕ} (hK : K ≤ K') : slCutN n K ≤ slCutN n K' := by
  unfold slCutN; gcongr

lemma slMinSpace_mono {n m K K' : ℕ} (hK : K ≤ K') : slMinSpace n m K ≤ slMinSpace n m K' := by
  have h := slCutN_mono (n := n) hK
  unfold slMinSpace; gcongr

lemma slFindCost_mono {n m K K' s k : ℕ} (hK : K ≤ K') :
    slFindCost n m K s k ≤ slFindCost n m K' s k := by
  have h := slCutN_mono (n := n) hK
  have h2 := slMinSpace_mono (n := n) (m := m) hK
  unfold slFindCost slLayerCost slRowCost slPairCost slSmallBound slAlphaCost slMinBound
    slWtsCost slWtvCost
  gcongr

lemma slRefineCost_mono {n K K' : ℕ} (hK : K ≤ K') : slRefineCost n K ≤ slRefineCost n K' := by
  unfold slRefineCost rfStepCost; gcongr

/-- Every bag has potential at least `1`, so a tree decomposition has at most `Φ(𝒯)` nodes. -/
lemma TreeDecomp.k_le_leanPot (D : TreeDecomp) (k : ℕ) : D.k ≤ D.leanPot k := by
  unfold TreeDecomp.leanPot
  calc D.k = ∑ _t : Fin D.k, 1 := by simp
    _ ≤ ∑ t : Fin D.k, bagPot k (D.bag t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      unfold bagPot
      split_ifs with h
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by wr_omega))
      · exact Nat.one_le_pow _ _ (by norm_num)

/-! ## The outcome of one round -/

/-- The outcome of one round on the tree decomposition `D`: `0`, when `D` has no
non-`k`-lean-witness (and `D' = D`), or the number of nodes of a tree decomposition `D'` with
adhesions of size `< k` and a smaller potential. In both cases `res` holds two cells. -/
def SlStepOut (G : Graph) (k : ℕ) (D D' : TreeDecomp) (rs : List ℕ) (r : ℕ) : Prop :=
  (r = 0 ∧ D' = D ∧ rs.length = 2 ∧ ∀ A B (x y : Fin D.k), ¬ D.IsNonLeanWitness G k A B x y) ∨
    (0 < r ∧ r = D'.k ∧ rs.length = 2 ∧ D'.IsTreeDecomposition G ∧
      (∀ a b : Fin D'.k, D'.tree.Adj a b → (D'.bag a ∩ D'.bag b).card < k) ∧
      D'.leanPot k < D.leanPot k)

/-! ## The program -/

/-- `slStep` is one round of the loop of Lemma 15.13: the search `fd` (`slFind`) with a work area
of `slMinSpace n m K` cells, and on a hit the refinement `rf` (`slRefine`). -/
wram_def slStep (fd rf : ℕ)
    (bm, dm, n, m, K, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M) {
  c := K * n * (n + 1)
  sp := 6 * (m * (c * c) + c * c) + 19 * c + 16 * n + 20
  r := fd(bm, dm, n, K, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
    io, ib, ie, h, res, ge, wa, out, sp)
  L := 0
  if r == 1 {
    L := rf(bm, dm, n, K, mR, mS, m2, res, kp, od, ps, B, M)
  }
  return L
}

/-- The spec of `slStep` on `(x, P)`: the decomposition `x.D` is at `(bm, dm)`, every buffer has
room for `P` nodes, and the work area at `h` has `slMinSpace n m P` cells. After the round,
`(bm, dm)` holds the decomposition `D'` of `SlStepOut`. -/
def slStepSpec (w : ℕ) : Spec (SlRowArg × ℕ) where
  pre := fun (x, P) args => ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ)
      (nm : ℕ) (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ)
      (mS : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (ge : ℕ) (wa : ℕ) (out : ℕ) (m2 : ℕ)
      (kp : ℕ) (od : ℕ) (ps : ℕ) (B : ℕ) (M : ℕ),
    ⌜args = [bm, dm, x.G.n, x.G.m, x.D.k, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M] ∧
      SlCond x.G x.s x.k x.D ∧ x.G.IsAdjList x.N ∧ x.q.Fits x.G.n x.s x.k x.vn ∧
      x.G.n ≤ x.vn ∧ x.vn < 2 ^ w ∧ x.rs.length = 2 ∧ SlWords w x.G.n P x.s x.k h ∧
      h + slMinSpace x.G.n x.G.m P < 2 ^ w ∧ RfWords w x.G.n P ∧ x.D.k + x.D.k + 1 ≤ P ∧
      B + P * x.G.n < 2 ^ w⌝ *
    Assn.list bm (x.D.slBM x.G.n) *
      Assn.list (bm + x.D.k * x.G.n) (List.replicate ((P - x.D.k) * x.G.n) 0) *
      Assn.list dm x.D.slDM *
      Assn.list (dm + x.D.k * x.D.k) (List.replicate (P * P - x.D.k * x.D.k) 0) *
      Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.q.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.q.ob * Assn.list vl x.q.vb *
      Assn.list l1 x.q.Z₁ * Assn.list l2 x.q.Z₂ * Assn.list dg x.q.Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (slMinSpace x.G.n x.G.m P) * Assn.list res x.rs *
      Assn.list ge x.G.encode * Assn.list wa (List.replicate x.G.n 0) *
      Assn.list out (List.replicate x.G.n 0) * Assn.list m2 (wsMarks x.G.n ∅) *
      Assn.list kp (List.replicate P 0) * Assn.list od (List.replicate P 0) *
      Assn.list ps (List.replicate P 0) * Assn.list B (List.replicate (P * x.G.n) 0) *
      Assn.list M (List.replicate (P * P) 0)
  post := fun (x, P) args r => ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ)
      (nm : ℕ) (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ)
      (mS : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (ge : ℕ) (wa : ℕ) (out : ℕ) (m2 : ℕ)
      (kp : ℕ) (od : ℕ) (ps : ℕ) (B : ℕ) (M : ℕ) (buf : List ℕ) (ob : List ℕ) (vb : List ℕ)
      (Z₁ : List ℕ) (Z₂ : List ℕ) (Zd : List ℕ) (rs : List ℕ) (D' : TreeDecomp),
    ⌜args = [bm, dm, x.G.n, x.G.m, x.D.k, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M] ∧
      SlScratch.Fits ⟨buf, ob, vb, Z₁, Z₂, Zd⟩ x.G.n x.s x.k x.vn ∧
      SlStepOut x.G x.k x.D D' rs r⌝ *
    Assn.list bm (D'.slBM x.G.n) *
      Assn.list (bm + D'.k * x.G.n) (List.replicate ((P - D'.k) * x.G.n) 0) *
      Assn.list dm D'.slDM *
      Assn.list (dm + D'.k * D'.k) (List.replicate (P * P - D'.k * D'.k) 0) *
      Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob * Assn.list vl vb *
      Assn.list l1 Z₁ * Assn.list l2 Z₂ * Assn.list dg Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (slMinSpace x.G.n x.G.m P) * Assn.list res rs *
      Assn.list ge x.G.encode * Assn.list wa (List.replicate x.G.n 0) *
      Assn.list out (List.replicate x.G.n 0) * Assn.list m2 (wsMarks x.G.n ∅) *
      Assn.list kp (List.replicate P 0) * Assn.list od (List.replicate P 0) *
      Assn.list ps (List.replicate P 0) * Assn.list B (List.replicate (P * x.G.n) 0) *
      Assn.list M (List.replicate (P * P) 0)

/-- The cost of one round for `n` vertices, `m` edges and `K` nodes: the search and the
refinement. -/
def slStepCost (n m K s k : ℕ) : ℕ := slFindCost n m K s k + slRefineCost n K + 100

set_option maxHeartbeats 3200000 in
theorem slStep_meets {w : ℕ} {p : Program} {f fd rf : ℕ} (hp : p.procs[f]? = some (slStep fd rf))
    (hfd : Meets w p fd ((slFindSpec w).withCost fun x _ =>
      slFindCost x.G.n x.G.m x.D.k x.s x.k))
    (hrf : Meets w p rf ((slRefineSpec w).withCost fun x _ => slRefineCost x.1.G.n x.1.D.k)) :
    Meets w p f ((slStepSpec w).withCost fun x _ =>
      slStepCost x.1.G.n x.1.G.m x.1.D.k x.1.s x.1.k) := by
  sep_enter ⟨x, P⟩ with hc hN hq hvn hvw hrs hwd hhT hRw hKP hBw
  have hKP' : x.D.k ≤ P := by wr_omega
  have hS := slMinSpace_mono (n := x.G.n) (m := x.G.m) hKP'
  have hSw : slMinSpace x.G.n x.G.m x.D.k < 2 ^ w := by wr_omega
  have hc1 : x.D.k * x.G.n ≤ x.D.k * x.G.n * (x.G.n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hSw' := hSw
  unfold slMinSpace slCutN at hSw'
  have hn1 : x.G.n + 1 < 2 ^ w := by wr_omega
  have hKn : x.D.k * x.G.n < 2 ^ w := by wr_omega
  sep_step
  sep_step
  have e : sp = slMinSpace x.G.n x.G.m x.D.k := by rw [hsp, hc_1]; rfl
  clear hsp
  subst e
  sep_apply (show Assn.tank h (slMinSpace x.G.n x.G.m P) =
      Assn.tank h (slMinSpace x.G.n x.G.m x.D.k) *
        Assn.tank (h + slMinSpace x.G.n x.G.m x.D.k)
          (slMinSpace x.G.n x.G.m P - slMinSpace x.G.n x.G.m x.D.k) by
    rw [slTank_join]; congr 1; wr_omega)
  have hwd' : SlWords w x.G.n x.D.k x.s x.k h := hwd.mono hKP'
  have hhT' : h + slMinSpace x.G.n x.G.m x.D.k < 2 ^ w := by wr_omega
  sep_step from x
  sep_apply (slTank_join h (slMinSpace x.G.n x.G.m x.D.k)
    (slMinSpace x.G.n x.G.m P - slMinSpace x.G.n x.G.m x.D.k))
  sep_apply (show Assn.tank h (slMinSpace x.G.n x.G.m x.D.k +
      (slMinSpace x.G.n x.G.m P - slMinSpace x.G.n x.G.m x.D.k)) =
      Assn.tank h (slMinSpace x.G.n x.G.m P) by congr 1; wr_omega)
  rcases h_2 with ⟨rfl, a, b, rfl, hmin⟩ | ⟨rfl, rfl, rfl, hl, hnone⟩
  · have hsep := hmin.1.1
    obtain ⟨hG, hD, -, hadh, hk, -⟩ := hc
    wr_set y : RfData := ⟨x.G, x.D, hD, R, Finset.range x.G.n \ R ∪ C, a, b⟩ with hy
    obtain ⟨hyD, hyadh, hypot⟩ := refine_step_td hG hD hk hadh hmin
    have hyk : y.out.k = y.ord.length := y.out_k
    have hypos : 0 < y.ord.length := y.ord_length_pos
    sep_step
    sep_step
    sep_step from ((y, C, P) : RfData × Finset ℕ × ℕ)
    sep_apply (show Assn.list (bm + y.ord.length * x.G.n)
        (List.replicate ((P - y.ord.length) * x.G.n) 0) =
        Assn.list (bm + y.out.k * x.G.n) (List.replicate ((P - y.out.k) * x.G.n) 0) by
      rw [hyk])
    sep_apply (show Assn.list (dm + y.ord.length * y.ord.length)
        (List.replicate (P * P - y.ord.length * y.ord.length) 0) =
        Assn.list (dm + y.out.k * y.out.k) (List.replicate (P * P - y.out.k * y.out.k) 0) by
      rw [hyk])
    sep_run
    · unfold slStepCost
      rw [show slRefineCost y.G.n y.D.k = slRefineCost x.G.n x.D.k from rfl]
      push_cast; wr_omega
    · exact Or.inr ⟨by wr_omega, by wr_omega, rfl, hyD, hyadh, hypot⟩
  · sep_step
    sep_step
    sep_run
    unfold slStepCost; push_cast; wr_omega

end MinorDecomp
