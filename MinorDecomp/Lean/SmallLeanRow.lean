module

public import MinorDecomp.Lean.SmallLeanPair
import MinorDecomp.Wram.FastArithHook

/-!
# The pairs at one distance (Lemma 15.22)

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) looks for a
witness "that minimizes the distance between `t₁` and `t₂`", and it does so "when allowing a factor
of `‖𝒯‖^{O(1)}`" by trying the pairs of nodes. We try the distances `d = 0, 1, …` in turn, and at
each distance all pairs `(t₁, t₂)` with `dist(t₁, t₂) = d`, so that the first hit is at the least
distance. `slRow` tries the pairs `(t₁, t₂)` at distance `d` for one `t₁`, and `slLayer` tries all
`t₁`. On a hit they write `t₁, t₂` into two cells at `res`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## One row -/

/-- `slRow` tests the pairs `(t₁, t₂)` with `dist(t₁, t₂) = d`, for all `t₂`, until a hit. -/
wram_def slRow (pr : ℕ)
    (bm, dm, n, K, t1, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h, d, res) {
  for t2 in 0 .. K {
    if mem[dm + t1 * K + t2] == d {
      r := pr(bm, dm, n, K, t1, t2, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB,
        mV, mR, mS, io, ib, ie, h)
      if r == 1 {
        mem[res] := t1
        mem[res + 1] := t2
        return 1
      }
    }
  }
  return 0
}

/-- The scratch contents of the tests: `buf`, `ob`, `vb` for `slBig` and `Z₁`, `Z₂`, `Zd` for
`slSmall`. -/
structure SlScratch where
  buf : List ℕ
  ob : List ℕ
  vb : List ℕ
  Z₁ : List ℕ
  Z₂ : List ℕ
  Zd : List ℕ

/-- The sizes of the scratch arrays. -/
def SlScratch.Fits (q : SlScratch) (n s k vn : ℕ) : Prop :=
  q.buf.length = s ∧ q.ob.length = s ∧ q.vb.length = vn ∧ q.Z₁.length = n ∧ q.Z₂.length = n ∧
    q.Zd.length = k + k

/-- The argument of `slRow`, `slLayer` and `slFind`: the graph with its adjacency lists, `s`,
`k`, the stored decomposition, the node `t₁` and the distance `d` (when they apply), the length of
the scratch array `vb`, and the contents of the scratch arrays and of the two cells `res`. -/
structure SlRowArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  D : TreeDecomp
  t₁ : ℕ
  d : ℕ
  vn : ℕ
  q : SlScratch
  rs : List ℕ

/-- The outcome of `slRow`: a hit `(t₁, t₂)` at distance `d` with the witness
`(R, (V(G) \ R) ∪ S, t₁, t₂)` and `res = [t₁, t₂]`, or no witness at a tested pair `(t₁, t₂)` at
distance `d`. -/
def SlRowOut (G : Graph) (s k : ℕ) (D : TreeDecomp) (t₁ d : ℕ) (R S : Finset ℕ)
    (rs : List ℕ) (r : ℕ) : Prop :=
  (r = 1 ∧ ∃ a b : Fin D.k, (a : ℕ) = t₁ ∧ rs = [t₁, b] ∧ D.tdist a b = d ∧
      D.IsNonLeanWitness G k R ((Finset.range G.n \ R) ∪ S) a b) ∨
    (r = 0 ∧ R = ∅ ∧ S = ∅ ∧ rs.length = 2 ∧
      ∀ a b : Fin D.k, (a : ℕ) = t₁ → D.tdist a b = d → D.SlTested s a b →
        ∀ A B, ¬ D.IsNonLeanWitness G k A B a b)

/-- One more column of a row. -/
lemma slRow_step {D : TreeDecomp} {P : Fin D.k → Fin D.k → Prop} {t₁ j : ℕ}
    (hold : ∀ a b : Fin D.k, (a : ℕ) = t₁ → (b : ℕ) < j → P a b)
    (hnew : ∀ a b : Fin D.k, (a : ℕ) = t₁ → (b : ℕ) = j → P a b) :
    ∀ a b : Fin D.k, (a : ℕ) = t₁ → (b : ℕ) < j + 1 → P a b := fun a b ha hb => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
  · exact hold a b ha h
  · exact hnew a b ha h

/-- The spec of `slRow`. -/
def slRowSpec (w : ℕ) : Spec SlRowArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, x.d, res] ∧
      x.t₁ < x.D.k ∧ SlCond x.G x.s x.k x.D ∧ x.G.IsAdjList x.N ∧ x.q.Fits x.G.n x.s x.k x.vn ∧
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
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, x.d, res] ∧
      SlScratch.Fits ⟨buf, ob, vb, Z₁, Z₂, Zd⟩ x.G.n x.s x.k x.vn ∧
      SlRowOut x.G x.s x.k x.D x.t₁ x.d R S rs r⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob * Assn.list vl vb *
      Assn.list l1 Z₁ * Assn.list l2 Z₂ * Assn.list dg Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n S) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n) * Assn.list res rs

/-- The cost of one row: `|V(T)|` tests. -/
def slRowCost (n m K s k : ℕ) : ℕ := K * (slPairCost n m K s k + 70) + 20

set_option maxHeartbeats 3200000 in
theorem slRow_meets {w : ℕ} {p : Program} {f pr : ℕ} (hp : p.procs[f]? = some (slRow pr))
    (hpr : Meets w p pr ((slPairSpec w).withCost fun x _ =>
      slPairCost x.G.n x.G.m x.D.k x.s x.k)) :
    Meets w p f ((slRowSpec w).withCost fun x _ => slRowCost x.G.n x.G.m x.D.k x.s x.k) := by
  sep_enter ⟨G, N, s, k, D, t₁, d, vn, q0, rs⟩ with ht₁ hc hN hq hvn hvw hrs hwd
  obtain ⟨W, hW⟩ : ∃ W, slPairCost G.n G.m D.k s k = W := ⟨_, rfl⟩
  unfold slRowCost
  rw [hW]
  have hKK := hwd.1.mul_K
  sep_for (fun j (q : SlScratch) => ⟨[bm, dm, G.n, D.k, t₁, s, k, o, nb, xm, st, dP, nm, obP, vl,
      l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie, h, d, res, j, 0],
      j ≤ D.k ∧ q.Fits G.n s k vn ∧
        ∀ a b : Fin D.k, (a : ℕ) = t₁ → (b : ℕ) < j → D.tdist a b = d → D.SlTested s a b →
          ∀ A B, ¬ D.IsNonLeanWitness G k A B a b,
      (D.k - j) * (W + 60) + 10,
      [Assn.list bm (D.slBM G.n), Assn.list dm D.slDM, Assn.adj o nb G.n N,
        Assn.list xm (wsMarks G.n ∅), Assn.list st (wsMarks G.n ∅), Assn.list dP q.buf,
        Assn.list nm (wsMarks G.n ∅), Assn.list obP q.ob, Assn.list vl q.vb,
        Assn.list l1 q.Z₁, Assn.list l2 q.Z₂, Assn.list dg q.Zd,
        Assn.list mA (wsMarks G.n ∅), Assn.list mB (wsMarks G.n ∅),
        Assn.list mV (List.replicate G.n 1), Assn.list mR (wsMarks G.n ∅),
        Assn.list mS (wsMarks G.n ∅), Wram.incAssn io ib ie G,
        Assn.tank h (Flow.flowSpace G.n), Assn.list res rs]⟩) with ⟨b0, o0, v0, z1, z2, zd⟩
  · have hj : t2 < D.k := hhi
    have hl : t₁ * D.k + t2 < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
    have e := D.getElem_slDM ht₁ hj hl
    obtain ⟨hb, ho, hv, hz1, hz2, hzd⟩ := hinv_1
    sep_step
    · rw [e] at hcond
      sep_step from (⟨G, N, s, k, D, ⟨t₁, ht₁⟩, ⟨t2, hj⟩, b0, o0, v0, z1, z2, zd⟩ : SlPairArg)
      sep_step
      · rcases h_7 with ⟨-, hwit⟩ | ⟨h0, -⟩
        swap
        · wr_omega
        obtain ⟨r0, r1, rfl⟩ : ∃ a b, rs = [a, b] := by
          match rs, hrs with
          | [a, b], _ => exact ⟨a, b, rfl⟩
        sep_step
        sep_step
        rw [show ([r0, r1].set 0 t₁).set 1 t2 = [t₁, t2] from rfl]
        have h1 : (1 : ℤ) ≤ ↑D.k - ↑t2 := by wr_omega
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ ↑W + 60)
        sep_run
        exact Or.inl ⟨rfl, ⟨t₁, ht₁⟩, ⟨t2, hj⟩, rfl, rfl, hcond, hwit⟩
      · rcases h_7 with ⟨h1, -⟩ | ⟨h0, hR, hS, hno⟩
        · exact absurd h1 hcond_1
        subst h0 hR hS
        sep_run
        sep_exists (⟨buf', ob', vb', Z₁', Z₂', Zd'⟩ : SlScratch)
        exact slRow_step hinv_2 fun a b ha hb => by
          obtain rfl : a = ⟨t₁, ht₁⟩ := Fin.ext ha
          obtain rfl : b = ⟨t2, hj⟩ := Fin.ext hb
          exact fun _ hT => hno hT
    · rw [e] at hcond
      sep_run
      sep_exists (⟨b0, o0, v0, z1, z2, zd⟩ : SlScratch)
      exact slRow_step hinv_2 fun a b ha hb hd => by
        rw [ha, hb] at hd
        exact absurd hd hcond
  · sep_run
    exact Or.inr ⟨rfl, rfl, rfl, hrs, fun a b ha hd hT A B => hinv_2 a b ha b.2 hd hT A B⟩

end MinorDecomp
