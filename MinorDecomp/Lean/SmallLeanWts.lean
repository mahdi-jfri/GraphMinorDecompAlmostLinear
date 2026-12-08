module

public import MinorDecomp.Lean.SmallLeanStore
public import MinorDecomp.Flow.WeightedCutMarks
import MinorDecomp.Wram.FastArithHook

/-!
# The weights of Lemma 15.22

To make a non-`k`-lean-witness minimal, Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`)
computes a separator of minimum weight `w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)`. This file computes
these weights from the bag marks `slBM` and the distance matrix `slDM` of the tree decomposition
(`SmallLeanStore.lean`).

The number `d_{t₁,t₂}(v)` is the least `dist(t, z)` over the nodes `t` whose bag contains `v` and
the nodes `z` on the `(t₁, t₂)`-path. By `onPath_iff`, `z` is on the path exactly when
`dist(t₁, z) + dist(z, t₂) = dist(t₁, t₂)`. So three nested loops over `v`, `t` and `z` compute
all weights in `O(n · |V(T)|²)` steps.

* `slWtt` runs the loop over `z` for fixed `v` and `t`, and returns the running minimum.
* `slWtv` runs the loop over `t` and writes the weight of `v`.
* `slWts` runs the loop over `v`.

Each loop is its own procedure, so that the registers kept from one step of a loop to the next
are only the running minimum and the counter.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open TreeDecomp

/-! ## The loop over `z` -/

/-- The running minimum over `z < |V(T)|` for one vertex `v` and one node `t`. The register `dd`
holds `dist(t₁, t₂)`. -/
wram_def slWtt (bm, dm, n, K, t1, t2, dd, v, t, cur) {
  for z in 0 .. K {
    if mem[bm + t * n + v] == 1 {
      if mem[dm + t1 * K + z] + mem[dm + z * K + t2] == dd {
        if mem[dm + t * K + z] < cur {
          cur := mem[dm + t * K + z]
        }
      }
    }
  }
  return cur
}

/-- The argument of the weight procedures: the decomposition, the number of vertices, the two
nodes, a vertex, a node and a running minimum. -/
structure SlWtArg where
  D : TreeDecomp
  n : ℕ
  t₁ : ℕ
  t₂ : ℕ
  v : ℕ
  t : ℕ
  c : ℕ

/-- `slWtt` returns the running minimum `mnr (slVDArg t₁ t₂ v t) c |V(T)|`. -/
def slWttSpec (w : ℕ) : Spec SlWtArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ),
    ⌜args = [bm, dm, x.n, x.D.k, x.t₁, x.t₂, x.D.tdist x.t₁ x.t₂, x.v, x.t, x.c] ∧
      x.D.tree.IsTree ∧ x.t₁ < x.D.k ∧ x.t₂ < x.D.k ∧ x.v < x.n ∧ x.t < x.D.k ∧
      x.c ≤ x.D.k ∧ SlFits w x.D.k x.n⌝ *
    Assn.list bm (x.D.slBM x.n) * Assn.list dm x.D.slDM
  post x args r := ⨆ (bm : ℕ) (dm : ℕ),
    ⌜args = [bm, dm, x.n, x.D.k, x.t₁, x.t₂, x.D.tdist x.t₁ x.t₂, x.v, x.t, x.c] ∧
      r = mnr (x.D.slVDArg x.t₁ x.t₂ x.v x.t) x.c x.D.k⌝ *
    Assn.list bm (x.D.slBM x.n) * Assn.list dm x.D.slDM

/-- One step of the running minimum when the pair `(t, z)` counts. -/
lemma mnr_slVDArg_pos {D : TreeDecomp} {t₁ t₂ v t z c : ℕ}
    (hc : v ∈ D.bag t ∧ D.tdist t₁ z + D.tdist z t₂ = D.tdist t₁ t₂) :
    mnr (D.slVDArg t₁ t₂ v t) c (z + 1) = min (mnr (D.slVDArg t₁ t₂ v t) c z) (D.tdist t z) := by
  rw [mnr_succ]
  unfold slVDArg
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]

/-- One step of the running minimum when the pair `(t, z)` does not count. -/
lemma mnr_slVDArg_neg {D : TreeDecomp} {t₁ t₂ v t z c : ℕ} (hcK : c ≤ D.k)
    (hc : ¬ (v ∈ D.bag t ∧ D.tdist t₁ z + D.tdist z t₂ = D.tdist t₁ t₂)) :
    mnr (D.slVDArg t₁ t₂ v t) c (z + 1) = mnr (D.slVDArg t₁ t₂ v t) c z := by
  rw [mnr_succ]
  unfold slVDArg
  rw [ite_eq_right hc]
  exact min_eq_left (le_trans (mnr_le_c _ _ _) hcK)

theorem slWtt_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slWtt) :
    Meets w p f ((slWttSpec w).withCost fun x _ => 70 * x.D.k + 20) := by
  sep_enter ⟨D, n, t₁, t₂, v, t, c⟩ with hT ht₁ ht₂ hv ht hc hw
  have hKn := hw.mul_n
  have hKK := hw.mul_K
  have hK0 : 0 < D.k := by wr_omega
  sep_for fun z => ⟨[bm, dm, n, D.k, t₁, t₂, D.tdist t₁ t₂, v, t,
      mnr (D.slVDArg t₁ t₂ v t) c z, z], z ≤ D.k, 60 * (D.k - z) + 5,
    [Assn.list bm (D.slBM n), Assn.list dm D.slDM]⟩
  · have hmc : mnr (D.slVDArg t₁ t₂ v t) c z ≤ D.k := le_trans (mnr_le_c _ _ _) hc
    have hl1 : t * n + v < (D.slBM n).length := by
      rw [length_slBM]; wr_nlinarith
    have hl2 : t₁ * D.k + z < D.slDM.length := by rw [length_slDM]; wr_nlinarith
    have hl3 : z * D.k + t₂ < D.slDM.length := by rw [length_slDM]; wr_nlinarith
    have hl4 : t * D.k + z < D.slDM.length := by rw [length_slDM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hv hl1
    have e2 := D.getElem_slDM ht₁ hhi hl2
    have e3 := D.getElem_slDM hhi ht₂ hl3
    have e4 := D.getElem_slDM ht hhi hl4
    have d2 := D.tdist_lt hT t₁ z hK0
    have d3 := D.tdist_lt hT z t₂ hK0
    have hsum : D.slDM[t₁ * D.k + z] + D.slDM[z * D.k + t₂] < 2 ^ w := by
      have : D.k + D.k < 2 ^ w := by wr_nlinarith
      rw [e2, e3]; wr_omega
    sep_step
    · rw [e1] at hcond
      have hvt : v ∈ D.bag t := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      sep_step
      · rw [e2, e3] at hcond_1
        have hpos := mnr_slVDArg_pos (c := c) ⟨hvt, hcond_1⟩
        sep_step
        · rw [e4] at hcond_2
          rw [hpos, min_eq_right hcond_2.le]
          sep_run
        · rw [e4] at hcond_2
          rw [hpos, min_eq_left hcond_2]
          sep_run
      · rw [e2, e3] at hcond_1
        rw [mnr_slVDArg_neg hc (fun h => hcond_1 h.2)]
        sep_run
    · rw [e1] at hcond
      have hvt : v ∉ D.bag t := by
        intro h; rw [ite_eq_left h] at hcond; exact hcond rfl
      rw [mnr_slVDArg_neg hc (fun h => hvt h.1)]
      sep_run
  · sep_run

/-! ## The loop over `t` -/

/-- The weight of one vertex `v`: the running minimum over all nodes `t`, then
`mem[wa + v] := |V(T)| · n + d_{t₁,t₂}(v)`. -/
wram_def slWtv (tt : ℕ) (bm, dm, wa, n, K, t1, t2, dd, v) {
  cur := K
  for t in 0 .. K {
    cur := tt(bm, dm, n, K, t1, t2, dd, v, t, cur)
  }
  mem[wa + v] := K * n + cur
  return 0
}

/-- `slWtv` writes the weight `slWt D n t₁ t₂ v` of `v` into the array `wa`. -/
def slWtvSpec (w : ℕ) : Spec (SlWtArg × List ℕ) where
  pre := fun (x, L) args => ⨆ (bm : ℕ) (dm : ℕ) (wa : ℕ),
    ⌜args = [bm, dm, wa, x.n, x.D.k, x.t₁, x.t₂, x.D.tdist x.t₁ x.t₂, x.v] ∧
      x.D.tree.IsTree ∧ x.t₁ < x.D.k ∧ x.t₂ < x.D.k ∧ x.v < x.n ∧ L.length = x.n ∧
      SlFits w x.D.k x.n⌝ *
    Assn.list bm (x.D.slBM x.n) * Assn.list dm x.D.slDM * Assn.list wa L
  post := fun (x, L) args r => ⨆ (bm : ℕ) (dm : ℕ) (wa : ℕ),
    ⌜args = [bm, dm, wa, x.n, x.D.k, x.t₁, x.t₂, x.D.tdist x.t₁ x.t₂, x.v] ∧ r = 0⌝ *
    Assn.list bm (x.D.slBM x.n) * Assn.list dm x.D.slDM *
      Assn.list wa (L.set x.v (x.D.slWt x.n x.t₁ x.t₂ x.v))

/-- The cost of `slWtv`: `|V(T)|` runs of `slWtt`. -/
def slWtvCost (K : ℕ) : ℕ := (70 * K + 60) * K + 40

theorem slWtv_meets {w : ℕ} {p : Program} {f tt : ℕ} (hp : p.procs[f]? = some (slWtv tt))
    (htt : Meets w p tt ((slWttSpec w).withCost fun x _ => 70 * x.D.k + 20)) :
    Meets w p f ((slWtvSpec w).withCost fun x _ => slWtvCost x.1.D.k) := by
  sep_enter ⟨⟨D, n, t₁, t₂, v, t0, c0⟩, L⟩ with hT ht₁ ht₂ hv hL hw
  have hKn := hw.mul_n
  sep_step
  sep_for fun t => ⟨[bm, dm, wa, n, D.k, t₁, t₂, D.tdist t₁ t₂, v,
      mnr2 (D.slVDArg t₁ t₂ v) D.k D.k t, t], t ≤ D.k, (70 * D.k + 50) * (D.k - t) + 20,
    [Assn.list bm (D.slBM n), Assn.list dm D.slDM, Assn.list wa L]⟩
  · have hmc : mnr2 (D.slVDArg t₁ t₂ v) D.k D.k t ≤ D.k := mnr2_le_c _ _ _ _
    sep_step from (SlWtArg.mk D n t₁ t₂ v t (mnr2 (D.slVDArg t₁ t₂ v) D.k D.k t))
  · have hmc : mnr2 (D.slVDArg t₁ t₂ v) D.k D.k D.k ≤ D.k := mnr2_le_c _ _ _ _
    have hst : D.k * n + mnr2 (D.slVDArg t₁ t₂ v) D.k D.k D.k < 2 ^ w := by wr_omega
    have hvl : v < L.length := by wr_omega
    sep_run
  · unfold slWtvCost; simp only [Nat.sub_zero]; push_cast; ring_nf; wr_omega

/-! ## The loop over `v` -/

/-- **The weights of Lemma 15.22**: `mem[wa + v] := |V(T)| · n + d_{t₁,t₂}(v)`
for every vertex `v < n`. -/
wram_def slWts (tv : ℕ) (bm, dm, wa, n, K, t1, t2) {
  dd := mem[dm + t1 * K + t2]
  for v in 0 .. n {
    x := tv(bm, dm, wa, n, K, t1, t2, dd, v)
  }
  return 0
}

/-- `slWts` writes the weights `slWt D n t₁ t₂ v` of all vertices `v < n` into the array `wa`,
which starts with zeros. By `slWt_eq`, for a tree decomposition of a graph on `n` vertices these
are the weights `w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)` of Lemma 15.22. -/
def slWtsSpec (w : ℕ) : Spec SlWtArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (wa : ℕ),
    ⌜args = [bm, dm, wa, x.n, x.D.k, x.t₁, x.t₂] ∧ x.D.tree.IsTree ∧ x.t₁ < x.D.k ∧
      x.t₂ < x.D.k ∧ SlFits w x.D.k x.n⌝ *
    Assn.list bm (x.D.slBM x.n) * Assn.list dm x.D.slDM * Assn.list wa (List.replicate x.n 0)
  post x args r := ⨆ (bm : ℕ) (dm : ℕ) (wa : ℕ),
    ⌜args = [bm, dm, wa, x.n, x.D.k, x.t₁, x.t₂] ∧ r = 0⌝ *
    Assn.list bm (x.D.slBM x.n) * Assn.list dm x.D.slDM *
      Assn.list wa ((List.range x.n).map (x.D.slWt x.n x.t₁ x.t₂))

/-- The cost of `slWts`: `n` runs of `slWtv`, so `O(n · |V(T)|²)`. -/
def slWtsCost (K n : ℕ) : ℕ := (slWtvCost K + 30) * n + 40

theorem slWts_meets {w : ℕ} {p : Program} {f tv : ℕ} (hp : p.procs[f]? = some (slWts tv))
    (htv : Meets w p tv ((slWtvSpec w).withCost fun x _ => slWtvCost x.1.D.k)) :
    Meets w p f ((slWtsSpec w).withCost fun x _ => slWtsCost x.D.k x.n) := by
  sep_enter ⟨D, n, t₁, t₂, v0, t0, c0⟩ with hT ht₁ ht₂ hw
  have hKK := hw.mul_K
  have hl0 : t₁ * D.k + t₂ < D.slDM.length := by rw [length_slDM]; wr_nlinarith
  have e0 := D.getElem_slDM ht₁ ht₂ hl0
  sep_step
  rw [e0] at hdd
  subst hdd
  sep_apply (show Assn.list wa (List.replicate n 0) =
    Assn.list wa (Flow.wcPre (D.slWt n t₁ t₂) n 0) by rw [Flow.wcPre_zero])
  sep_for fun v => ⟨[bm, dm, wa, n, D.k, t₁, t₂, D.tdist t₁ t₂, v, 0], v ≤ n,
      (slWtvCost D.k + 20) * (n - v) + 20,
    [Assn.list bm (D.slBM n), Assn.list dm D.slDM,
      Assn.list wa (Flow.wcPre (D.slWt n t₁ t₂) n v)]⟩
  · sep_step from (SlWtArg.mk D n t₁ t₂ v 0 0, Flow.wcPre (D.slWt n t₁ t₂) n v)
    exact Flow.wcPre_set _ _ _
  · rw [Flow.wcPre_full]
    sep_run
  · unfold slWtsCost; simp only [Nat.sub_zero]; push_cast; ring_nf; wr_omega

end MinorDecomp
