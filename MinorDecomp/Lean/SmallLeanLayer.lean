module

public import MinorDecomp.Lean.SmallLeanRow
import MinorDecomp.Wram.FastArithHook

/-!
# All pairs at one distance (Lemma 15.22)

`slLayer` runs `slRow` for every node `t₁`: it tests all pairs `(t₁, t₂)` of nodes at distance `d`
until a hit.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- `slLayer` tests the pairs at distance `d`, until a hit. -/
wram_def slLayer (rw : ℕ)
    (bm, dm, n, K, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h, d, res) {
  for t1 in 0 .. K {
    r := rw(bm, dm, n, K, t1, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR,
      mS, io, ib, ie, h, d, res)
    if r == 1 {
      return 1
    }
  }
  return 0
}

/-- The outcome of `slLayer`: a hit `(t₁, t₂)` at distance `d` with the witness
`(R, (V(G) \ R) ∪ S, t₁, t₂)` and `res = [t₁, t₂]`, or no witness at a tested pair at distance
`d`. -/
def SlLayerOut (G : Graph) (s k : ℕ) (D : TreeDecomp) (d : ℕ) (R S : Finset ℕ) (rs : List ℕ)
    (r : ℕ) : Prop :=
  (r = 1 ∧ ∃ a b : Fin D.k, rs = [(a : ℕ), (b : ℕ)] ∧ D.tdist a b = d ∧
      D.IsNonLeanWitness G k R ((Finset.range G.n \ R) ∪ S) a b) ∨
    (r = 0 ∧ R = ∅ ∧ S = ∅ ∧ rs.length = 2 ∧
      ∀ a b : Fin D.k, D.tdist a b = d → D.SlTested s a b →
        ∀ A B, ¬ D.IsNonLeanWitness G k A B a b)

/-- The spec of `slLayer` (the node `t₁` of the argument is not used). -/
def slLayerSpec (w : ℕ) : Spec SlRowArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, x.d, res] ∧
      SlCond x.G x.s x.k x.D ∧ x.G.IsAdjList x.N ∧ x.q.Fits x.G.n x.s x.k x.vn ∧
      x.G.n ≤ x.vn ∧ x.vn < 2 ^ w ∧ x.rs.length = 2 ∧ SlWords w x.G.n x.D.k x.s x.k h⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.q.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.q.ob * Assn.list vl x.q.vb *
      Assn.list l1 x.q.Z₁ * Assn.list l2 x.q.Z₂ * Assn.list dg x.q.Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n) * Assn.list res x.rs
  post x args r := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (buf : List ℕ) (ob : List ℕ) (vb : List ℕ)
      (Z₁ : List ℕ) (Z₂ : List ℕ) (Zd : List ℕ) (R : Finset ℕ) (S : Finset ℕ) (rs : List ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, x.d, res] ∧
      SlScratch.Fits ⟨buf, ob, vb, Z₁, Z₂, Zd⟩ x.G.n x.s x.k x.vn ∧
      SlLayerOut x.G x.s x.k x.D x.d R S rs r⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob * Assn.list vl vb *
      Assn.list l1 Z₁ * Assn.list l2 Z₂ * Assn.list dg Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n S) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n) * Assn.list res rs

/-- The cost of one distance: `|V(T)|` rows. -/
def slLayerCost (n m K s k : ℕ) : ℕ := K * (slRowCost n m K s k + 55) + 20

/-- One more row. -/
lemma slLayer_step {D : TreeDecomp} {P : Fin D.k → Fin D.k → Prop} {j : ℕ}
    (hold : ∀ a b : Fin D.k, (a : ℕ) < j → P a b)
    (hnew : ∀ a b : Fin D.k, (a : ℕ) = j → P a b) :
    ∀ a b : Fin D.k, (a : ℕ) < j + 1 → P a b := fun a b ha => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
  · exact hold a b h
  · exact hnew a b h

set_option maxHeartbeats 3200000 in
theorem slLayer_meets {w : ℕ} {p : Program} {f rw : ℕ} (hp : p.procs[f]? = some (slLayer rw))
    (hrw : Meets w p rw ((slRowSpec w).withCost fun x _ =>
      slRowCost x.G.n x.G.m x.D.k x.s x.k)) :
    Meets w p f ((slLayerSpec w).withCost fun x _ => slLayerCost x.G.n x.G.m x.D.k x.s x.k) := by
  sep_enter ⟨G, N, s, k, D, t₀, d, vn, q0, rs⟩ with hc hN hq hvn hvw hrs hwd
  obtain ⟨W, hW⟩ : ∃ W, slRowCost G.n G.m D.k s k = W := ⟨_, rfl⟩
  unfold slLayerCost
  rw [hW]
  sep_for (fun j (q : SlScratch × List ℕ) => ⟨[bm, dm, G.n, D.k, s, k, o, nb, xm, st, dP, nm,
      obP, vl, l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie, h, d, res, j, 0],
      j ≤ D.k ∧ q.1.Fits G.n s k vn ∧ q.2.length = 2 ∧
        ∀ a b : Fin D.k, (a : ℕ) < j → D.tdist a b = d → D.SlTested s a b →
          ∀ A B, ¬ D.IsNonLeanWitness G k A B a b,
      (D.k - j) * (W + 45) + 10,
      [Assn.list bm (D.slBM G.n), Assn.list dm D.slDM, Assn.adj o nb G.n N,
        Assn.list xm (wsMarks G.n ∅), Assn.list st (wsMarks G.n ∅), Assn.list dP q.1.buf,
        Assn.list nm (wsMarks G.n ∅), Assn.list obP q.1.ob, Assn.list vl q.1.vb,
        Assn.list l1 q.1.Z₁, Assn.list l2 q.1.Z₂, Assn.list dg q.1.Zd,
        Assn.list mA (wsMarks G.n ∅), Assn.list mB (wsMarks G.n ∅),
        Assn.list mV (List.replicate G.n 1), Assn.list mR (wsMarks G.n ∅),
        Assn.list mS (wsMarks G.n ∅), Wram.incAssn io ib ie G,
        Assn.tank h (Flow.flowSpace G.n), Assn.list res q.2]⟩) with ⟨⟨b0, o0, v0, z1, z2, zd⟩, r0⟩
  · have hj : t1 < D.k := hhi
    sep_step from (⟨G, N, s, k, D, t1, d, vn, ⟨b0, o0, v0, z1, z2, zd⟩, r0⟩ : SlRowArg)
    sep_step
    · rcases h_2 with ⟨-, a, b, ha, hrs', hd, hwit⟩ | ⟨h0, -⟩
      swap
      · wr_omega
      have h1 : (1 : ℤ) ≤ ↑D.k - ↑t1 := by wr_omega
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ ↑W + 45)
      sep_run
      exact Or.inl ⟨rfl, a, b, by rw [hrs', ha], hd, hwit⟩
    · rcases h_2 with ⟨h1, -⟩ | ⟨h0, hR, hS, hl, hno⟩
      · exact absurd h1 hcond
      subst h0 hR hS
      sep_run
      sep_exists ((⟨buf, ob, vb, Z₁, Z₂, Zd⟩ : SlScratch), rs_1)
      exact slLayer_step hinv_3 fun a b ha => hno a b ha
  · sep_run
    exact Or.inr ⟨rfl, rfl, rfl, hinv_2, fun a b hd hT A B => hinv_3 a b a.2 hd hT A B⟩

end MinorDecomp
