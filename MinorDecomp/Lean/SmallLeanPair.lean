module

public import MinorDecomp.Lean.SmallLeanBig
public import MinorDecomp.Lean.SmallLeanSearch
import MinorDecomp.Wram.FastArithHook

/-!
# The test of one pair of nodes (Lemma 15.22)

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) looks for a
non-`k`-lean-witness `(A, B, t₁, t₂)` for given nodes `t₁, t₂`. By Lemmas 15.1 and 15.3 it is
enough to test the pairs with `t₁ = t₂ = t` and `|bag(t)| ≥ 2s`, and the pairs where both bags
have fewer than `2s` vertices (`SlTested`, `exists_minDist_slTested`). `slPair` counts the two
bags and runs the matching test: `slBig` for a big bag, `slSmall` for two small bags. Any other
pair is not tested.

On a hit, the witness is `(R, (V(G) \ R) ∪ S, t₁, t₂)` with the marks of `R` and `S`; otherwise
no witness of a tested pair has the nodes `t₁, t₂` (`SlPairOut`).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- When every bag lies in `{0, …, n - 1}`, the list of `bag(t)` has `|bag(t)|` entries. -/
lemma TreeDecomp.length_slBagL {D : TreeDecomp} {n : ℕ} (hsub : ∀ t, D.bag t ⊆ Finset.range n)
    (t : ℕ) : (D.slBagL n t).length = (D.bag t).card := by
  rw [← TreeDecomp.toFinset_slBagL hsub t, List.toFinset_card_of_nodup]
  unfold TreeDecomp.slBagL
  exact (List.nodup_range).filter _

/-- The outcome of the test of the pair `t₁, t₂`: `1` with a witness
`(R, (V(G) \ R) ∪ S, t₁, t₂)`, or `0` (with `R = S = ∅`) when the pair is not tested or has no
witness. -/
def SlPairOut (G : Graph) (s k : ℕ) (D : TreeDecomp) (t₁ t₂ : Fin D.k) (R S : Finset ℕ)
    (r : ℕ) : Prop :=
  (r = 1 ∧ D.IsNonLeanWitness G k R ((Finset.range G.n \ R) ∪ S) t₁ t₂) ∨
    (r = 0 ∧ R = ∅ ∧ S = ∅ ∧
      (D.SlTested s t₁ t₂ → ∀ A B, ¬ D.IsNonLeanWitness G k A B t₁ t₂))

/-- `slPair` tests the pair `t₁, t₂`. -/
wram_def slPair (bl big sm : ℕ)
    (bm, dm, n, K, t1, t2, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h) {
  b1 := bl(bm, n, t1, l1)
  b2 := bl(bm, n, t2, l2)
  r := 0
  if b1 < s + s {
    if b2 < s + s {
      r := sm(bm, dm, n, K, t1, t2, k, l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie, h)
    }
  } else {
    if t1 == t2 {
      r := big(bm, n, t1, o, nb, s, k, xm, st, dP, nm, obP, vl, mR, mS)
    }
  }
  return r
}

/-- The argument of `slPair`: the graph with its adjacency lists, `s`, `k`, the stored
decomposition with the two nodes, and the contents of the scratch arrays of `slBig` and
`slSmall`. -/
structure SlPairArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  D : TreeDecomp
  t₁ : Fin D.k
  t₂ : Fin D.k
  buf : List ℕ
  ob : List ℕ
  vb : List ℕ
  Z₁ : List ℕ
  Z₂ : List ℕ
  Zd : List ℕ

/-- The conditions of Lemma 15.22 on the graph and the decomposition: `G` is `(s, k)`-unbreakable,
`1 ≤ k ≤ s`, and every adhesion of `D` has fewer than `k` vertices. -/
def SlCond (G : Graph) (s k : ℕ) (D : TreeDecomp) : Prop :=
  G.IsValid ∧ D.IsTreeDecomposition G ∧ G.IsUnbreakable s k ∧
    (∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k) ∧ 1 ≤ k ∧ k ≤ s

/-- The size conditions of the programs of Lemma 15.22. -/
def SlWords (w n K s k h : ℕ) : Prop :=
  SlFits w K n ∧ h + Flow.flowSpace n < 2 ^ w ∧ k + k < 2 ^ w ∧ s + s + 2 < 2 ^ w ∧ 15 < 2 ^ w

/-- The spec of `slPair`. -/
def slPairSpec (w : ℕ) : Spec SlPairArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2,
        dg, mA, mB, mV, mR, mS, io, ib, ie, h] ∧
      SlCond x.G x.s x.k x.D ∧ x.G.IsAdjList x.N ∧ x.buf.length = x.s ∧ x.ob.length = x.s ∧
      x.G.n ≤ x.vb.length ∧ x.vb.length < 2 ^ w ∧ x.Z₁.length = x.G.n ∧ x.Z₂.length = x.G.n ∧
      x.Zd.length = x.k + x.k ∧ SlWords w x.G.n x.D.k x.s x.k h⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.ob * Assn.list vl x.vb *
      Assn.list l1 x.Z₁ * Assn.list l2 x.Z₂ * Assn.list dg x.Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n)
  post x args r := ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ)
      (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (buf' : List ℕ) (ob' : List ℕ) (vb' : List ℕ)
      (Z₁' : List ℕ) (Z₂' : List ℕ) (Zd' : List ℕ) (R : Finset ℕ) (S : Finset ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2,
        dg, mA, mB, mV, mR, mS, io, ib, ie, h] ∧
      buf'.length = x.s ∧ ob'.length = x.s ∧ vb'.length = x.vb.length ∧
      Z₁'.length = x.G.n ∧ Z₂'.length = x.G.n ∧ Zd'.length = x.k + x.k ∧
      SlPairOut x.G x.s x.k x.D x.t₁ x.t₂ R S r⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf' *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob' * Assn.list vl vb' *
      Assn.list l1 Z₁' * Assn.list l2 Z₂' * Assn.list dg Zd' *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n S) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n)

/-- A bound on the cost of the test of two small bags: `O(|V(T)|² n)` for `α`, and
`(2s + 2)^{2k}` flow tests. -/
def slSmallBound (n m K s k : ℕ) : ℕ :=
  2 * (40 * n + 20) + slAlphaCost K n + (s + s + 2) ^ (k + k) * (slLeafCost n m k + 160) + 80

/-- The cost of `slPair`: the two bag counts, and the test of the big bag or of the two small
bags. This is `s^{O(k)} · ‖G‖^{O(1)} · |V(T)|²`. -/
def slPairCost (n m K s k : ℕ) : ℕ :=
  2 * (40 * n + 20) + slBigCost s k n + slSmallBound n m K s k + 60

/-- The outcome of `slSmall` with `kk = k` is an outcome of the pair. -/
lemma slPairOut_of_small {G : Graph} (hG : G.IsValid) {s k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {t₁ t₂ : Fin D.k} {R S : Finset ℕ} {r : ℕ}
    (h : SlSmallOut G D k (D.slAlpha G.n k t₁ t₂) t₁ t₂ R S r) :
    SlPairOut G s k D t₁ t₂ R S r := by
  rcases h with ⟨h1, h'⟩ | ⟨h0, hR, hS, h'⟩
  · subst h1
    exact Or.inl ⟨rfl, isNonLeanWitness_of_slSmallOut hD (Or.inl ⟨rfl, h'⟩)⟩
  · subst h0
    exact Or.inr ⟨rfl, hR, hS, fun _ A B =>
      not_isNonLeanWitness_of_slSmall hG hD (Or.inr ⟨rfl, hR, hS, h'⟩) A B⟩

/-- The outcome of `slBig` at a node `t` with `|bag(t)| ≥ s` is an outcome of the pair `t, t`. -/
lemma slPairOut_of_big {G : Graph} {s k : ℕ} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    {t : Fin D.k} (ht : s ≤ (D.bag t).card) {R S : Finset ℕ} {r : ℕ}
    (h : SlBigOut G s k D t R S r) : SlPairOut G s k D t t R S r := by
  rcases h with ⟨h1, hws⟩ | ⟨h0, hR, hS, hnone⟩
  · exact Or.inl ⟨h1, hws.1⟩
  · exact Or.inr ⟨h0, hR, hS, fun _ A B =>
      TreeDecomp.not_isNonLeanWitness_big hD hunbr hadh ht hnone A B⟩

set_option maxHeartbeats 1600000 in
theorem slPair_meets {w : ℕ} {p : Program} {f bl big sm : ℕ}
    (hp : p.procs[f]? = some (slPair bl big sm))
    (hbl : Meets w p bl ((slBagListSpec w).withCost fun x _ => 40 * x.2.1 + 20))
    (hbig : Meets w p big ((slBigSpec w).withCost fun x _ => slBigCost x.s x.k x.G.n))
    (hsm : Meets w p sm ((slSmallSpec w).withCost fun x _ => slSmallCost x)) :
    Meets w p f ((slPairSpec w).withCost fun x _ =>
      slPairCost x.G.n x.G.m x.D.k x.s x.k) := by
  sep_enter ⟨G, N, s, k, D, t₁, t₂, buf, ob, vb, Z₁, Z₂, Zd⟩ with hc hN hbuf hob hvn hvw hZ₁
    hZ₂ hZd hwd
  obtain ⟨hG, hD, hunbr, hadh, hk, hks⟩ := hc
  obtain ⟨hfit, hh, hkw, hsw, hw15⟩ := hwd
  have hw : 1 < 2 ^ w := by wr_omega
  have hKn := hfit.mul_n
  have hK : D.k * G.n < 2 ^ w := by wr_omega
  have hsub := TreeDecomp.bag_subset_range hD
  have hc₁ := TreeDecomp.length_slBagL hsub t₁
  have hc₂ := TreeDecomp.length_slBagL hsub t₂
  have hl₁ := D.length_slBagL_le G.n t₁
  have hl₂ := D.length_slBagL_le G.n t₂
  have hZ₁' : (D.slBagL G.n t₁ ++ Z₁.drop (D.slBagL G.n t₁).length).length = G.n := by
    simp; wr_omega
  have hZ₂' : (D.slBagL G.n t₂ ++ Z₂.drop (D.slBagL G.n t₂).length).length = G.n := by
    simp; wr_omega
  sep_step from (D, G.n, (t₁ : ℕ), Z₁)
  sep_step from (D, G.n, (t₂ : ℕ), Z₂)
  sep_step
  sep_step
  · sep_step
    · sep_step from (⟨G, D, k, t₁, t₂, D.slBagL G.n t₁ ++ Z₁.drop (D.slBagL G.n t₁).length,
        D.slBagL G.n t₂ ++ Z₂.drop (D.slBagL G.n t₂).length, Zd⟩ : SlSmallArg)
      have h1' : (D.slBagL G.n t₁).length ≤ min (s + s) G.n := le_min (by wr_omega) hl₁
      have h2' : (D.slBagL G.n t₂).length ≤ min (s + s) G.n := le_min (by wr_omega) hl₂
      have hsb := slSmallCost_le (x := ⟨G, D, k, t₁, t₂, D.slBagL G.n t₁ ++ Z₁.drop
        (D.slBagL G.n t₁).length, D.slBagL G.n t₂ ++ Z₂.drop (D.slBagL G.n t₂).length, Zd⟩)
        (b := min (s + s) G.n) h1' h2' (min_le_right _ _)
      have hpow : (min (s + s) G.n + 2) ^ (k + k) ≤ (s + s + 2) ^ (k + k) :=
        Nat.pow_le_pow_left (by wr_omega) _
      have hpm := Nat.mul_le_mul_right (slLeafCost G.n G.m k + 160) hpow
      have hout := slPairOut_of_small (s := s) hG hD h_4
      sep_run
      unfold slPairCost slSmallBound
      simp only at hsb
      push_cast
      wr_nlinarith
    · sep_run
      · have : 2 * (40 * G.n + 20) + 60 ≤ slPairCost G.n G.m D.k s k := by
          unfold slPairCost; wr_omega
        wr_omega
      · refine Or.inr ⟨rfl, rfl, rfl, fun hT => ?_⟩
        exfalso
        rcases hT with ⟨-, h2⟩ | ⟨-, h2⟩ <;> wr_omega
  · sep_step
    · have e : t₁ = t₂ := Fin.ext hcond_1
      subst e
      sep_step from (⟨G, N, s, k, D, t₁, buf, ob, vb⟩ : SlBigArg)
      have hout := slPairOut_of_big hD hunbr hadh (t := t₁) (by wr_omega) h_4
      sep_run
      have : 2 * (40 * G.n + 20) + slBigCost s k G.n + 60 ≤ slPairCost G.n G.m D.k s k := by
        unfold slPairCost; wr_omega
      wr_omega
    · sep_run
      · have : 2 * (40 * G.n + 20) + 60 ≤ slPairCost G.n G.m D.k s k := by
          unfold slPairCost; wr_omega
        wr_omega
      · refine Or.inr ⟨rfl, rfl, rfl, fun hT => ?_⟩
        exfalso
        rcases hT with ⟨h1, -⟩ | ⟨h2, -⟩
        · exact hcond_1 (congrArg Fin.val h1)
        · wr_omega

end MinorDecomp
