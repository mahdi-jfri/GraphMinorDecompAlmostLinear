module

public import MinorDecomp.Lean.SmallLeanLoopStep
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 15.13: the refinement loop

**Korhonen, Lemma 15.13** (`lem:leanalgsmall`): given
integers `s ≥ k ≥ 1` and an `(s, k)`-unbreakable graph `G`, one can find a `k`-lean tree
decomposition of `G` in time `s^{O(k)} · ‖G‖^{O(1)}`.

The proof keeps a tree decomposition `𝒯` with `adhsize(𝒯) < k`. It starts with one bag that holds
all vertices, and refines `𝒯` along a minimal non-`k`-lean-witness as long as there is one. The
program `slLean` does this with the round `slStep`:

* the start `slOneBag` has the potential `Φ(𝒯) = bagPot k (V(G))`, which is `2^{O(k)} · |V(G)|`;
* each round either finds that `𝒯` has no non-`k`-lean-witness, and then `𝒯` is `k`-lean by
  Observation 3.4 (`TreeDecomp.isLean_iff_no_nonLeanWitness`), or it lowers `Φ(𝒯)` by at least
  one (`SlStepOut`);
* every bag has potential at least `1`, so `𝒯` never has more than `Φ(𝒯) ≤ bagPot k (V(G))`
  nodes (`TreeDecomp.k_le_leanPot`), and every round costs at most the cost of a round with
  `bagPot k (V(G))` nodes.

So there are at most `bagPot k (V(G)) + 1` rounds, each of cost `s^{O(k)} · ‖G‖^{O(1)}`, as the
paper says. The buffers have room for `P ≥ 2 · bagPot k (V(G)) + 1` nodes, which is the room that
one refinement step needs.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The start: one bag -/

/-- The tree decomposition of a graph on `n` vertices with one bag `{0, …, n - 1}`, where the loop
of Lemma 15.13 starts. -/
def slOneBag (n : ℕ) : TreeDecomp := ⟨[List.range n], []⟩

@[simp] lemma slOneBag_k (n : ℕ) : (slOneBag n).k = 1 := rfl

lemma slOneBag_bag (n t : ℕ) (ht : t < 1) : (slOneBag n).bag t = Finset.range n := by
  obtain rfl : t = 0 := by wr_omega
  ext v; simp [slOneBag, TreeDecomp.bag]

lemma slOneBag_not_adj (n : ℕ) (a b : Fin (slOneBag n).k) : ¬ (slOneBag n).tree.Adj a b := by
  rintro ⟨-, e, he, -⟩
  simp [slOneBag] at he

lemma slOneBag_isTreeDecomposition {G : Graph} (hG : G.IsValid) :
    (slOneBag G.n).IsTreeDecomposition G := by
  have hbag : ∀ t : Fin (slOneBag G.n).k, (slOneBag G.n).bag t = Finset.range G.n := fun t =>
    slOneBag_bag G.n t (by have := t.2; simpa using this)
  have hT : (slOneBag G.n).tree.IsTree := by
    have : Nonempty (Fin (slOneBag G.n).k) := ⟨⟨0, by simp⟩⟩
    have : Subsingleton (Fin (slOneBag G.n).k) := ⟨fun a b => by
      have ha := a.2; have hb := b.2; simp at ha hb; ext; wr_omega⟩
    exact SimpleGraph.IsTree.of_subsingleton
  let t0 : Fin (slOneBag G.n).k := ⟨0, by simp⟩
  refine ⟨by simp [slOneBag], by simp [slOneBag], hT, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t v hv; rw [hbag t, Finset.mem_range] at hv; exact hv
  · intro v hv; exact ⟨t0, by rw [hbag, Finset.mem_range]; exact hv⟩
  · intro e he
    obtain ⟨h1, h2⟩ := hG e he
    exact ⟨t0, by rw [hbag, Finset.mem_range]; exact h1, by rw [hbag, Finset.mem_range]; exact h2⟩
  · intro v hv
    have hmem : v ∈ (slOneBag G.n).bag t0 := by rw [hbag, Finset.mem_range]; exact hv
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨t0, hmem⟩⟩ }
    have heq : a = b := by
      apply Subtype.ext; apply Fin.ext
      have ha : a.1.1 < 1 := a.1.2
      have hb : b.1.1 < 1 := b.1.2
      wr_omega
    rw [heq]

lemma slBM_slOneBag (n : ℕ) : (slOneBag n).slBM n = List.replicate n 1 := by
  simp [TreeDecomp.slBM, slOneBag_bag n 0 (by wr_omega), wsMarks_range_eq]

lemma slDM_slOneBag (n : ℕ) : (slOneBag n).slDM = [0] := by
  simp only [TreeDecomp.slDM, slOneBag_k, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true]
  unfold TreeDecomp.tdist
  split_ifs with hh
  · exact SimpleGraph.dist_self
  · exact absurd ⟨by simp, by simp⟩ hh

lemma leanPot_slOneBag (n k : ℕ) : (slOneBag n).leanPot k = bagPot k (Finset.range n) := by
  unfold TreeDecomp.leanPot
  rw [Fintype.sum_eq_single ⟨0, by simp⟩ (fun t ht => absurd (Fin.ext (by
    have := t.2; simp at this; simp; wr_omega)) ht)]
  rw [slOneBag_bag n 0 (by wr_omega)]

lemma slStepCost_mono {n m K K' s k : ℕ} (hK : K ≤ K') :
    slStepCost n m K s k ≤ slStepCost n m K' s k := by
  unfold slStepCost
  have h1 := slFindCost_mono (n := n) (m := m) (s := s) (k := k) hK
  have h2 := slRefineCost_mono (n := n) hK
  wr_omega

/-! ## The loop -/

/-- `slLean` is the algorithm of Lemma 15.13: it writes the one bag `V(G)` at `bm`, and then runs
the round `sp` (`slStep`) until it returns `0`. A round that refines returns the new number of
nodes, which the next round reads from `K`. At the end, `K` is the number of nodes. -/
wram_def slLean (sp fl : ℕ)
    (bm, dm, n, m, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
      io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M) {
  z := fl(bm, n, 1)
  K := 1
  g := 1
  while g {
    K := g
    g := sp(bm, dm, n, m, K, s, k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR,
      mS, io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M)
  }
  return K
}

/-- The argument of `slLean`: the graph with its adjacency lists, `s` and `k`, the length of the
scratch array `vb`, the contents of the scratch arrays and of the two cells `res`, and the number
`P` of nodes that the buffers have room for. -/
structure SlLeanArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  vn : ℕ
  q : SlScratch
  rs : List ℕ
  P : ℕ

/-- The spec of `slLean`. Before, the buffers for the decomposition (`bm`, `dm`) and for the
refinement are clear. After, `(bm, dm)` holds a `k`-lean tree decomposition `D` of `G`, and the
result is its number of nodes. -/
def slLeanSpec (w : ℕ) : Spec SlLeanArg where
  pre := fun x args => ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ)
      (nm : ℕ) (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ)
      (mS : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (ge : ℕ) (wa : ℕ) (out : ℕ) (m2 : ℕ)
      (kp : ℕ) (od : ℕ) (ps : ℕ) (B : ℕ) (M : ℕ),
    ⌜args = [bm, dm, x.G.n, x.G.m, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M] ∧
      x.G.IsValid ∧ x.G.IsUnbreakable x.s x.k ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      x.G.IsAdjList x.N ∧ x.q.Fits x.G.n x.s x.k x.vn ∧
      x.G.n ≤ x.vn ∧ x.vn < 2 ^ w ∧ x.rs.length = 2 ∧ SlWords w x.G.n x.P x.s x.k h ∧
      h + slMinSpace x.G.n x.G.m x.P < 2 ^ w ∧ RfWords w x.G.n x.P ∧
      2 * bagPot x.k (Finset.range x.G.n) + 1 ≤ x.P ∧ B + x.P * x.G.n < 2 ^ w⌝ *
    Assn.list bm (List.replicate (x.P * x.G.n) 0) * Assn.list dm (List.replicate (x.P * x.P) 0) *
      Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.q.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.q.ob * Assn.list vl x.q.vb *
      Assn.list l1 x.q.Z₁ * Assn.list l2 x.q.Z₂ * Assn.list dg x.q.Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (slMinSpace x.G.n x.G.m x.P) * Assn.list res x.rs *
      Assn.list ge x.G.encode * Assn.list wa (List.replicate x.G.n 0) *
      Assn.list out (List.replicate x.G.n 0) * Assn.list m2 (wsMarks x.G.n ∅) *
      Assn.list kp (List.replicate x.P 0) * Assn.list od (List.replicate x.P 0) *
      Assn.list ps (List.replicate x.P 0) * Assn.list B (List.replicate (x.P * x.G.n) 0) *
      Assn.list M (List.replicate (x.P * x.P) 0)
  post := fun x args r => ⨆ (bm : ℕ) (dm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ)
      (nm : ℕ) (obP : ℕ) (vl : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ)
      (mS : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (res : ℕ) (ge : ℕ) (wa : ℕ) (out : ℕ) (m2 : ℕ)
      (kp : ℕ) (od : ℕ) (ps : ℕ) (B : ℕ) (M : ℕ) (buf : List ℕ) (ob : List ℕ) (vb : List ℕ)
      (Z₁ : List ℕ) (Z₂ : List ℕ) (Zd : List ℕ) (rs : List ℕ) (D : TreeDecomp),
    ⌜args = [bm, dm, x.G.n, x.G.m, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M] ∧
      SlScratch.Fits ⟨buf, ob, vb, Z₁, Z₂, Zd⟩ x.G.n x.s x.k x.vn ∧ rs.length = 2 ∧
      D.IsLean x.G x.k ∧ r = D.k ∧ D.k ≤ bagPot x.k (Finset.range x.G.n)⌝ *
    Assn.list bm (D.slBM x.G.n) *
      Assn.list (bm + D.k * x.G.n) (List.replicate ((x.P - D.k) * x.G.n) 0) *
      Assn.list dm D.slDM *
      Assn.list (dm + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0) *
      Assn.adj o nb x.G.n x.N *
      Assn.list xm (wsMarks x.G.n ∅) * Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob * Assn.list vl vb *
      Assn.list l1 Z₁ * Assn.list l2 Z₂ * Assn.list dg Zd *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (slMinSpace x.G.n x.G.m x.P) * Assn.list res rs *
      Assn.list ge x.G.encode * Assn.list wa (List.replicate x.G.n 0) *
      Assn.list out (List.replicate x.G.n 0) * Assn.list m2 (wsMarks x.G.n ∅) *
      Assn.list kp (List.replicate x.P 0) * Assn.list od (List.replicate x.P 0) *
      Assn.list ps (List.replicate x.P 0) * Assn.list B (List.replicate (x.P * x.G.n) 0) *
      Assn.list M (List.replicate (x.P * x.P) 0)

/-- The cost of Lemma 15.13 for `n` vertices and `m` edges: at most `Φ₀ + 1` rounds with
`Φ₀ = bagPot k (V(G)) ≤ 4^{4k} · (n + 1)` (`bagPot_range_le`), each with at most `Φ₀` nodes. With
`slFindCost` this is `s^{O(k)} · ‖G‖^{O(1)}`. -/
def slLeanCost (n m s k : ℕ) : ℕ :=
  (bagPot k (Finset.range n) + 1) * (slStepCost n m (bagPot k (Finset.range n)) s k + 60) +
    14 * n + 60

/-- The start has potential at most `4^{4k} · (n + 1)`, which is `2^{O(k)} · |V(G)|`. -/
lemma bagPot_range_le (n k : ℕ) : bagPot k (Finset.range n) ≤ 4 ^ (4 * k) * (n + 1) := by
  unfold bagPot
  rw [Finset.card_range]
  split_ifs with h
  · exact Nat.mul_le_mul_left _ (by wr_omega)
  · calc 4 ^ n ≤ 4 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
      _ ≤ 4 ^ (4 * k) * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)

/-- The potential `Φ(𝒯)`, as a name that the unifier does not unfold (it is the measure of the
loop). -/
@[irreducible] noncomputable def slPot (k : ℕ) (D : TreeDecomp) : ℕ := D.leanPot k

lemma slPot_eq (k : ℕ) (D : TreeDecomp) : slPot k D = D.leanPot k := by unfold slPot; rfl

/-- The invariant of the loop of `slLean` at the tree decomposition `D`, the flag `g` (the last
result of the round), the value `K` of the register `K`, the scratch arrays `q` and the cells
`rs`: `D` is a tree decomposition with adhesions of size `< k` and potential at most `Φ₀`, the
scratch arrays have their sizes, `rs` has two cells, and either the last round found no witness
(`g = 0`, and `K` is the number of nodes of `D`), or `g` is the number of nodes of `D`. -/
def SlLoopInv (G : Graph) (s k vn Φ₀ : ℕ) (D : TreeDecomp) (g K : ℕ) (q : SlScratch)
    (rs : List ℕ) : Prop :=
  D.IsTreeDecomposition G ∧ (∀ a b : Fin D.k, D.tree.Adj a b → (D.bag a ∩ D.bag b).card < k) ∧
    D.leanPot k ≤ Φ₀ ∧ q.Fits G.n s k vn ∧
    ((g = 0 ∧ K = D.k ∧ rs.length = 2 ∧
        ∀ A B (a b : Fin D.k), ¬ D.IsNonLeanWitness G k A B a b) ∨
      (g = D.k ∧ rs.length = 2))

set_option maxHeartbeats 600000 in
/-- **Korhonen, Lemma 15.13** (`lem:leanalgsmall`): `slLean` returns a `k`-lean tree
decomposition of the `(s, k)`-unbreakable graph `G`, in time `slLeanCost n m s k`. -/
theorem slLean_meets {w : ℕ} {p : Program} {f sp fl : ℕ} (hp : p.procs[f]? = some (slLean sp fl))
    (hsp : Meets w p sp ((slStepSpec w).withCost fun x _ =>
      slStepCost x.1.G.n x.1.G.m x.1.D.k x.1.s x.1.k))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((slLeanSpec w).withCost fun x _ => slLeanCost x.G.n x.G.m x.s x.k) := by
  sep_enter x with hG hunbr hk hks hN hq hvn hvw hrs hwd hhT hRw hP hBw
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ Φ₀, bagPot x.k (Finset.range x.G.n) = Φ₀ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, slStepCost x.G.n x.G.m Φ₀ x.s x.k + 60 = T := ⟨_, rfl⟩
  unfold slLeanCost
  rw [hΦ₀, hT]
  rw [hΦ₀] at hP
  have hw1 : 1 < 2 ^ w := by have := hRw.2; wr_omega
  sep_apply (assn_list_replicate_split bm x.G.n (x.P * x.G.n) ((x.P - 1) * x.G.n) 0 (by
    obtain ⟨c, hc⟩ : ∃ c, x.P = c + 1 := ⟨x.P - 1, by wr_omega⟩
    rw [hc, Nat.add_sub_cancel]; ring))
  sep_apply (assn_list_replicate_split dm 1 (x.P * x.P) (x.P * x.P - 1) 0 (by
    have : 1 ≤ x.P * x.P := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by wr_omega) (by wr_omega))
    wr_omega))
  sep_step from ((List.replicate x.G.n 0, 1) : List ℕ × ℕ)
  sep_step
  sep_step
  sep_apply (show Assn.list bm (List.replicate (List.replicate x.G.n 0).length 1) *
      Assn.list (bm + x.G.n) (List.replicate ((x.P - 1) * x.G.n) 0) =
      Assn.list bm ((slOneBag x.G.n).slBM x.G.n) *
      Assn.list (bm + (slOneBag x.G.n).k * x.G.n)
        (List.replicate ((x.P - (slOneBag x.G.n).k) * x.G.n) 0) by
    rw [slBM_slOneBag, slOneBag_k, List.length_replicate, Nat.one_mul])
  sep_apply (show Assn.list dm (List.replicate 1 0) *
      Assn.list (dm + 1) (List.replicate (x.P * x.P - 1) 0) =
      Assn.list dm (slOneBag x.G.n).slDM *
      Assn.list (dm + (slOneBag x.G.n).k * (slOneBag x.G.n).k)
        (List.replicate (x.P * x.P - (slOneBag x.G.n).k * (slOneBag x.G.n).k) 0) by
    rw [slDM_slOneBag, slOneBag_k]; rfl)
  sep_while (fun (a : TreeDecomp × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ) =>
    (⟨[bm, dm, x.G.n, x.G.m, x.s, x.k, o, nb, xm, st, dP, nm, obP, vl, l1, l2, dg,
        mA, mB, mV, mR, mS, io, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M, 0,
        a.2.2.1, a.2.1],
      SlLoopInv x.G x.s x.k x.vn Φ₀ a.1 a.2.1 a.2.2.1
        ⟨a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.1⟩ a.2.2.2.2.2.2.2.2.2,
      (slPot x.k a.1 + min a.2.1 1) * T + 20,
      [Assn.list bm (a.1.slBM x.G.n),
        Assn.list (bm + a.1.k * x.G.n) (List.replicate ((x.P - a.1.k) * x.G.n) 0),
        Assn.list dm a.1.slDM,
        Assn.list (dm + a.1.k * a.1.k) (List.replicate (x.P * x.P - a.1.k * a.1.k) 0),
        Assn.adj o nb x.G.n x.N,
        Assn.list xm (wsMarks x.G.n ∅), Assn.list st (wsMarks x.G.n ∅),
        Assn.list dP a.2.2.2.1,
        Assn.list nm (wsMarks x.G.n ∅), Assn.list obP a.2.2.2.2.1, Assn.list vl a.2.2.2.2.2.1,
        Assn.list l1 a.2.2.2.2.2.2.1, Assn.list l2 a.2.2.2.2.2.2.2.1,
        Assn.list dg a.2.2.2.2.2.2.2.2.1,
        Assn.list mA (wsMarks x.G.n ∅), Assn.list mB (wsMarks x.G.n ∅),
        Assn.list mV (List.replicate x.G.n 1), Assn.list mR (wsMarks x.G.n ∅),
        Assn.list mS (wsMarks x.G.n ∅), Wram.incAssn io ib ie x.G,
        Assn.tank h (slMinSpace x.G.n x.G.m x.P), Assn.list res a.2.2.2.2.2.2.2.2.2,
        Assn.list ge x.G.encode, Assn.list wa (List.replicate x.G.n 0),
        Assn.list out (List.replicate x.G.n 0), Assn.list m2 (wsMarks x.G.n ∅),
        Assn.list kp (List.replicate x.P 0), Assn.list od (List.replicate x.P 0),
        Assn.list ps (List.replicate x.P 0), Assn.list B (List.replicate (x.P * x.G.n) 0),
        Assn.list M (List.replicate (x.P * x.P) 0)]⟩ : SInv))
    (fun a => slPot x.k a.1 + min a.2.1 1)
    from (slOneBag x.G.n, 1, 1, x.q.buf, x.q.ob, x.q.vb, x.q.Z₁, x.q.Z₂, x.q.Zd, x.rs)
    with ⟨D, g, K, buf, ob, vb, Z₁, Z₂, Zd, rs⟩
  · obtain ⟨hD, hadh, hpot, hqf, ⟨hg0, -, -⟩ | ⟨hgk, hrs2⟩⟩ := hinv
    · exact absurd hg0 hcond
    subst hgk
    have hc : SlCond x.G x.s x.k D := ⟨hG, hD, hunbr, hadh, hk, hks⟩
    have hkpot := D.k_le_leanPot x.k
    have hKP : D.k + D.k + 1 ≤ x.P := by wr_omega
    have hKΦ : D.k ≤ Φ₀ := by wr_omega
    have hcost := slStepCost_mono (n := x.G.n) (m := x.G.m) (s := x.s) (k := x.k) hKΦ
    have hm1 : min D.k 1 = 1 := by wr_omega
    have hc' : (slStepCost x.G.n x.G.m D.k x.s x.k : ℤ) + 43 ≤ T := by
      exact_mod_cast (show slStepCost x.G.n x.G.m D.k x.s x.k + 43 ≤ T by wr_omega)
    sep_step
    sep_step from (((⟨x.G, x.N, x.s, x.k, D, 0, 0, x.vn, ⟨buf, ob, vb, Z₁, Z₂, Zd⟩, rs⟩ :
      SlRowArg), x.P) : SlRowArg × ℕ)
    · -- the credits of the next turn
      rcases h_3 with ⟨rfl, rfl, -⟩ | ⟨hgpos, -, -, -, -, hpot'⟩
      · rw [hm1, show min 0 1 = 0 from rfl]; push_cast; ring_nf; wr_linarith
      · have hm2 : min g 1 = 1 := by wr_omega
        have hlt : slPot x.k D' + 1 ≤ slPot x.k D := by rw [slPot_eq, slPot_eq]; wr_omega
        have hmul : ((slPot x.k D' : ℤ) + 1) * T ≤ (slPot x.k D : ℤ) * T :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
        rw [hm1, hm2]; push_cast; ring_nf; ring_nf at hmul; wr_linarith
    · -- the measure goes down
      rcases h_3 with ⟨rfl, rfl, -⟩ | ⟨hgpos, -, -, -, -, hpot'⟩
      · wr_omega
      · rw [slPot_eq, slPot_eq]; wr_omega
    · -- the invariant of the next turn
      rcases h_3 with ⟨rfl, rfl, hl, hnone⟩ | ⟨hgpos, hgk', hrs', hD', hadh', hpot'⟩
      · exact ⟨hD, hadh, hpot, h_1, Or.inl ⟨rfl, rfl, hl, hnone⟩⟩
      · exact ⟨hD', hadh', by wr_omega, h_1, Or.inr ⟨hgk', hrs'⟩⟩
  · obtain ⟨hD, hadh, hpot, hqf, ⟨-, rfl, hl, hnone⟩ | ⟨hgk, -⟩⟩ := hinv
    · have hlean : D.IsLean x.G x.k := (TreeDecomp.isLean_iff_no_nonLeanWitness hD).mpr
        ⟨hadh, fun ⟨A, B, t₁, t₂, hw⟩ => hnone A B t₁ t₂ hw⟩
      have hkΦ : D.k ≤ bagPot x.k (Finset.range x.G.n) := by
        have := D.k_le_leanPot x.k; wr_omega
      sep_run
    · exfalso
      have : Nonempty (Fin D.k) := hD.2.2.1.1.nonempty
      have := Fin.pos_iff_nonempty.mpr this
      wr_omega
  · rw [slPot_eq, leanPot_slOneBag, hΦ₀, List.length_replicate, min_self]
    push_cast; ring_nf; wr_omega
  · exact ⟨slOneBag_isTreeDecomposition hG, fun a b h => absurd h (slOneBag_not_adj _ a b),
      by rw [leanPot_slOneBag, hΦ₀], hq, Or.inr ⟨rfl, hrs⟩⟩

end MinorDecomp
