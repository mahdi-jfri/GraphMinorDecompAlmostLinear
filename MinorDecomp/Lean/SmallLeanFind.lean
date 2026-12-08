module

public import MinorDecomp.Lean.SmallLeanLayer
public import MinorDecomp.Lean.SmallLeanMin
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 15.22: a minimal non-`k`-lean-witness

**Korhonen, Lemma 15.22** (`lem:smallleanfindminiwitness`): let `G` be
`(s, k)`-unbreakable with `k ≤ s`, and let `𝒯` be a tree decomposition of `G` with adhesions of
size `< k`. In time `s^{O(k)} · ‖G‖^{O(1)} · ‖𝒯‖^{O(1)}` one can find a minimal
non-`k`-lean-witness for `𝒯`, or conclude that `𝒯` has no non-`k`-lean-witness.

`slFind` tries the distances `d = 0, 1, …, |V(T)| - 1` in turn (`slLayer`). At the first hit, at
the nodes `t₁, t₂` with `dist(t₁, t₂) = d`, no tested pair at a smaller distance has a witness, so
by `exists_minDist_slTested` no witness at all has its nodes closer than `d` (`slFind_minDist`).
Then `slMin` makes the witness minimal (`isMinNonLeanWitness_of_slMinOut`). If no distance gives
a hit, no tested pair has a witness, and so no witness exists (`slFind_none`).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The mathematics of the search over the distances -/

/-- A hit at distance `d`, when no tested pair at a smaller distance has a witness, has its nodes
at the least distance among all witnesses. -/
lemma slFind_minDist {G : Graph} {s k : ℕ} {D : TreeDecomp} (hc : SlCond G s k D) {d : ℕ}
    (hinv : ∀ a b : Fin D.k, D.tdist a b < d → D.SlTested s a b →
      ∀ A B, ¬ D.IsNonLeanWitness G k A B a b)
    {a b : Fin D.k} (hab : D.tdist a b = d) :
    ∀ A' B' (x y : Fin D.k), D.IsNonLeanWitness G k A' B' x y →
      D.tree.dist a b ≤ D.tree.dist x y := by
  obtain ⟨-, hD, hunbr, hadh, -, hks⟩ := hc
  intro A' B' x y hw
  obtain ⟨A₀, B₀, x₀, y₀, hw₀, hT₀, hmin⟩ :=
    TreeDecomp.exists_minDist_slTested hks hD hunbr hadh ⟨A', B', x, y, hw⟩
  have hd : d ≤ D.tree.dist x₀ y₀ := by
    by_contra hlt
    push Not at hlt
    exact hinv x₀ y₀ (by rw [TreeDecomp.tdist_fin]; exact hlt) hT₀ A₀ B₀ hw₀
  rw [← TreeDecomp.tdist_fin, hab]
  exact le_trans hd (hmin A' B' x y hw)

/-- When no tested pair at a distance `< |V(T)|` has a witness, there is no witness. -/
lemma slFind_none {G : Graph} {s k : ℕ} {D : TreeDecomp} (hc : SlCond G s k D)
    (hinv : ∀ a b : Fin D.k, D.tdist a b < D.k → D.SlTested s a b →
      ∀ A B, ¬ D.IsNonLeanWitness G k A B a b) :
    ∀ A B (x y : Fin D.k), ¬ D.IsNonLeanWitness G k A B x y := by
  obtain ⟨-, hD, hunbr, hadh, -, hks⟩ := hc
  intro A B x y hw
  obtain ⟨A₀, B₀, x₀, y₀, hw₀, hT₀, -⟩ :=
    TreeDecomp.exists_minDist_slTested hks hD hunbr hadh ⟨A, B, x, y, hw⟩
  exact hinv x₀ y₀ (D.tdist_lt hD.2.2.1 x₀ y₀ (by have := x₀.2; wr_omega)) hT₀ A₀ B₀ hw₀

/-! ## The program -/

/-- `slFind` is the algorithm of Lemma 15.22. -/
wram_def slFind (ly mn : ℕ)
    (bm, dm, n, K, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h, res, ge, wa, out, T) {
  for d in 0 .. K {
    r := ly(bm, dm, n, K, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h, d, res)
    if r == 1 {
      t1 := mem[res]
      t2 := mem[res + 1]
      x := mn(bm, dm, n, K, t1, t2, ge, wa, mR, mS, mA, mB, out, mV, io, ib, ie, h, T)
      return 1
    }
  }
  return 0
}

/-- The outcome of Lemma 15.22: `1` with a minimal non-`k`-lean-witness
`(R, (V(G) \ R) ∪ C, t₁, t₂)` and `res = [t₁, t₂]`, or `0` (with `R = C = ∅`) when `𝒯` has no
non-`k`-lean-witness. -/
def SlFindOut (G : Graph) (k : ℕ) (D : TreeDecomp) (R C : Finset ℕ) (rs : List ℕ) (r : ℕ) :
    Prop :=
  (r = 1 ∧ ∃ a b : Fin D.k, rs = [(a : ℕ), (b : ℕ)] ∧
      D.IsMinNonLeanWitness G k R ((Finset.range G.n \ R) ∪ C) a b) ∨
    (r = 0 ∧ R = ∅ ∧ C = ∅ ∧ rs.length = 2 ∧
      ∀ A B (x y : Fin D.k), ¬ D.IsNonLeanWitness G k A B x y)

/-- The spec of `slFind` (the node `t₁` and the distance `d` of the argument are not used). The
work area at `h` has `slMinSpace n m |V(T)|` cells. -/
def slFindSpec (w : ℕ) : Spec SlRowArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (ge : ℕ) (wa : ℕ) (out : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, slMinSpace x.G.n x.G.m x.D.k] ∧
      SlCond x.G x.s x.k x.D ∧ x.G.IsAdjList x.N ∧ x.q.Fits x.G.n x.s x.k x.vn ∧
      x.G.n ≤ x.vn ∧ x.vn < 2 ^ w ∧ x.rs.length = 2 ∧ SlWords w x.G.n x.D.k x.s x.k h ∧
      h + slMinSpace x.G.n x.G.m x.D.k < 2 ^ w⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.q.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.q.ob * Assn.list vl x.q.vb *
      Assn.list l1 x.q.Z₁ * Assn.list l2 x.q.Z₂ * Assn.list dg x.q.Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (slMinSpace x.G.n x.G.m x.D.k) * Assn.list res x.rs *
      Assn.list ge x.G.encode * Assn.list wa (List.replicate x.G.n 0) *
      Assn.list out (List.replicate x.G.n 0)
  post x args r := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (ge : ℕ) (wa : ℕ) (out : ℕ) (buf : List ℕ)
      (ob : List ℕ) (vb : List ℕ) (Z₁ : List ℕ) (Z₂ : List ℕ) (Zd : List ℕ) (R : Finset ℕ)
      (C : Finset ℕ) (rs : List ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, slMinSpace x.G.n x.G.m x.D.k] ∧
      SlScratch.Fits ⟨buf, ob, vb, Z₁, Z₂, Zd⟩ x.G.n x.s x.k x.vn ∧
      SlFindOut x.G x.k x.D R C rs r⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob * Assn.list vl vb *
      Assn.list l1 Z₁ * Assn.list l2 Z₂ * Assn.list dg Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n C) * Wram.incAssn io ib ie x.G *
      Assn.tank h (slMinSpace x.G.n x.G.m x.D.k) * Assn.list res rs *
      Assn.list ge x.G.encode * Assn.list wa (List.replicate x.G.n 0) *
      Assn.list out (List.replicate x.G.n 0)

/-- The cost of Lemma 15.22: `|V(T)|` distances, then the minimalization. With `slPairCost` this
is `|V(T)|³ · s^{O(k)} · ‖G‖^{O(1)} + (‖G‖ · |V(T)|)^{O(1)}`, the bound
`s^{O(k)} · ‖G‖^{O(1)} · ‖𝒯‖^{O(1)}` of the lemma. -/
def slFindCost (n m K s k : ℕ) : ℕ := K * (slLayerCost n m K s k + 50) + slMinBound n m K + 100

set_option maxHeartbeats 3200000 in
theorem slFind_meets {w : ℕ} {p : Program} {f ly mn : ℕ} (hp : p.procs[f]? = some (slFind ly mn))
    (hly : Meets w p ly ((slLayerSpec w).withCost fun x _ =>
      slLayerCost x.G.n x.G.m x.D.k x.s x.k))
    (hmn : Meets w p mn ((slMinSpec w).withCost fun x _ => slMinCost x)) :
    Meets w p f ((slFindSpec w).withCost fun x _ => slFindCost x.G.n x.G.m x.D.k x.s x.k) := by
  sep_enter ⟨G, N, s, k, D, t₀, d₀, vn, q0, rs⟩ with hc hN hq hvn hvw hrs hwd hhT
  obtain ⟨W, hW⟩ : ∃ W, slLayerCost G.n G.m D.k s k = W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, slMinBound G.n G.m D.k = M := ⟨_, rfl⟩
  unfold slFindCost
  rw [hW, hM]
  have hG := hc.1
  have hD := hc.2.1
  obtain ⟨hfit, hh, hkw, hsw, hw15⟩ := hwd
  have hfs : Flow.flowSpace G.n ≤ slMinSpace G.n G.m D.k := by
    unfold Flow.flowSpace slMinSpace; wr_omega
  sep_apply (show Assn.tank h (slMinSpace G.n G.m D.k) = Assn.tank h (Flow.flowSpace G.n) *
      Assn.tank (h + Flow.flowSpace G.n) (slMinSpace G.n G.m D.k - Flow.flowSpace G.n) by
    rw [slTank_join]; congr 1; wr_omega)
  sep_for (fun j (q : SlScratch × List ℕ) => ⟨[bm, dm, G.n, D.k, s, k, o, nb, xm, st, dP, nm,
      obP, vl, l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out,
      slMinSpace G.n G.m D.k, j, 0, 0, 0, 0],
      j ≤ D.k ∧ q.1.Fits G.n s k vn ∧ q.2.length = 2 ∧
        ∀ a b : Fin D.k, D.tdist a b < j → D.SlTested s a b →
          ∀ A B, ¬ D.IsNonLeanWitness G k A B a b,
      (D.k - j) * (W + 40) + M + 60,
      [Assn.list bm (D.slBM G.n), Assn.list dm D.slDM, Assn.adj o nb G.n N,
        Assn.list xm (wsMarks G.n ∅), Assn.list st (wsMarks G.n ∅), Assn.list dP q.1.buf,
        Assn.list nm (wsMarks G.n ∅), Assn.list obP q.1.ob, Assn.list vl q.1.vb,
        Assn.list l1 q.1.Z₁, Assn.list l2 q.1.Z₂, Assn.list dg q.1.Zd,
        Assn.list mA (wsMarks G.n ∅), Assn.list mB (wsMarks G.n ∅),
        Assn.list mV (List.replicate G.n 1), Assn.list mR (wsMarks G.n ∅),
        Assn.list mS (wsMarks G.n ∅), Wram.incAssn io ib ie G,
        Assn.tank h (Flow.flowSpace G.n),
        Assn.tank (h + Flow.flowSpace G.n) (slMinSpace G.n G.m D.k - Flow.flowSpace G.n),
        Assn.list res q.2, Assn.list ge G.encode, Assn.list wa (List.replicate G.n 0),
        Assn.list out (List.replicate G.n 0)]⟩) with ⟨⟨b0, o0, v0, z1, z2, zd⟩, r0⟩
  · have hj : d < D.k := hhi
    sep_step from (⟨G, N, s, k, D, 0, d, vn, ⟨b0, o0, v0, z1, z2, zd⟩, r0⟩ : SlRowArg)
    sep_step
    · rcases h_2 with ⟨-, a, b, hrs', hd, hwit⟩ | ⟨h0, -⟩
      swap
      · wr_omega
      subst hrs'
      sep_step
      sep_step
      have e1 : t1 = a := by rw [ht1]; rfl
      have e2 : t2 = b := by rw [ht2]; rfl
      subst e1 e2
      sep_apply (slTank_join h (Flow.flowSpace G.n) (slMinSpace G.n G.m D.k - Flow.flowSpace G.n))
      sep_apply (show Assn.tank h (Flow.flowSpace G.n +
          (slMinSpace G.n G.m D.k - Flow.flowSpace G.n)) = Assn.tank h (slMinSpace G.n G.m D.k) by
        congr 1; wr_omega)
      obtain ⟨hwc, -⟩ := slMinSpace_ge hD a b
      sep_step from (⟨G, D, a, b, R, S, slMinSpace G.n G.m D.k⟩ : SlMinArg)
      have hmc := slMinCost_le (x := ⟨G, D, a, b, R, S, slMinSpace G.n G.m D.k⟩) hG hD rfl
      have h1 : (1 : ℤ) ≤ ↑D.k - ↑d := by wr_omega
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ ↑W + 40)
      have hmc' : (slMinCost ⟨G, D, a, b, R, S, slMinSpace G.n G.m D.k⟩ : ℤ) ≤ M := by
        rw [← hM]; exact_mod_cast hmc
      sep_run
      exact Or.inl ⟨rfl, a, b, rfl, isMinNonLeanWitness_of_slMinOut hG hD hwit
        (slFind_minDist hc hinv_3 hd) h_3⟩
    · rcases h_2 with ⟨h1, -⟩ | ⟨h0, hR, hS, hl, hno⟩
      · exact absurd h1 hcond
      subst h0 hR hS
      sep_run
      sep_exists ((⟨buf, ob, vb, Z₁, Z₂, Zd⟩ : SlScratch), rs_1)
      intro a b hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
      · exact hinv_3 a b h'
      · exact hno a b h'
  · sep_apply (slTank_join h (Flow.flowSpace G.n) (slMinSpace G.n G.m D.k - Flow.flowSpace G.n))
    sep_apply (show Assn.tank h (Flow.flowSpace G.n +
        (slMinSpace G.n G.m D.k - Flow.flowSpace G.n)) = Assn.tank h (slMinSpace G.n G.m D.k) by
      congr 1; wr_omega)
    sep_run
    exact Or.inr ⟨rfl, rfl, rfl, hinv_2, slFind_none hc fun a b hlt hT A B => hinv_3 a b hlt hT A B⟩

end MinorDecomp
