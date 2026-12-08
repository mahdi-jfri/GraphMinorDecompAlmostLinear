module

public import MinorDecomp.Lean.SmallLeanStore
import MinorDecomp.Wram.FastArithHook

/-!
# The least `(t₁, t₂)`-adhesion (for Lemma 15.22)

For two nodes `t₁, t₂`, the test of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) compares
a flow with `α`, "the minimum size of a `(t₁, t₂)`-adhesion". This file computes `α` from the bag
marks and the distance matrix, capped at a number `kk` (the test only uses `min(|X₁|, α)` with
`|X₁| ≤ k`, so the cap `kk = k` changes nothing).

By `isPathAdhesion_iff`, the `(t₁, t₂)`-adhesions are the sets `bag(x) ∩ bag(y)` for the edges
`xy` with `dist(t₁, x) + 1 + dist(y, t₂) = dist(t₁, t₂)`, and `xy` is an edge exactly when
`dist(x, y) = 1`. So `α` is a minimum over pairs of nodes (`slAlpha`).

* `slAlpha_le_adh`: `α` is at most the size of every `(t₁, t₂)`-adhesion.
* `slAlpha_cases`: `α = kk`, or `α` is the size of some `(t₁, t₂)`-adhesion.
* `slInter` counts `|bag(x) ∩ bag(y)|` and `slAlphaP` computes `α`, in `O(|V(T)|² · n)` steps.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace TreeDecomp

/-! ## The math -/

/-- The term of the minimum `α` at the pair `(x, y)`: `|bag(x) ∩ bag(y)|` when `xy` is an edge
of the `(t₁, t₂)`-path, and the cap `kk` otherwise. -/
noncomputable def slAlArg (D : TreeDecomp) (n kk t₁ t₂ : ℕ) (x y : ℕ) : ℕ :=
  if D.tdist x y = 1 ∧ D.tdist t₁ x + 1 + D.tdist y t₂ = D.tdist t₁ t₂ then
    ((Finset.range n).filter fun v => v ∈ D.bag x ∧ v ∈ D.bag y).card
  else kk

/-- The least size of a `(t₁, t₂)`-adhesion, capped at `kk`. -/
noncomputable def slAlpha (D : TreeDecomp) (n kk t₁ t₂ : ℕ) : ℕ :=
  mnr2 (D.slAlArg n kk t₁ t₂) kk D.k D.k

lemma slAlpha_le (D : TreeDecomp) (n kk t₁ t₂ : ℕ) : D.slAlpha n kk t₁ t₂ ≤ kk :=
  mnr2_le_c _ _ _ _

lemma filter_bag_inter {D : TreeDecomp} {n : ℕ} (hsub : ∀ t, D.bag t ⊆ Finset.range n)
    (x y : ℕ) :
    ((Finset.range n).filter fun v => v ∈ D.bag x ∧ v ∈ D.bag y) = D.bag x ∩ D.bag y := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h => h.2, fun h => ⟨hsub x h.1, h⟩⟩

/-- `α` is at most the size of every `(t₁, t₂)`-adhesion. -/
lemma slAlpha_le_adh {D : TreeDecomp} (hT : D.tree.IsTree) {n : ℕ}
    (hsub : ∀ t, D.bag t ⊆ Finset.range n) (kk : ℕ) {t₁ t₂ : Fin D.k} {S : Finset ℕ}
    (hS : D.IsPathAdhesion t₁ t₂ S) : D.slAlpha n kk t₁ t₂ ≤ S.card := by
  obtain ⟨x, y, hxy, hd, rfl⟩ := (D.isPathAdhesion_iff hT t₁ t₂ S).mp hS
  have hle := mnr2_le (D.slAlArg n kk t₁ t₂) kk D.k (T := D.k) x.2 y.2
  have hc1 : D.tdist x y = 1 := by
    rw [D.tdist_fin]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hc2 : D.tdist t₁ x + 1 + D.tdist y t₂ = D.tdist t₁ t₂ := by
    rw [D.tdist_fin, D.tdist_fin, D.tdist_fin]; exact hd
  have harg : D.slAlArg n kk t₁ t₂ x y = (D.bag x ∩ D.bag y).card := by
    unfold slAlArg
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc1, hc2⟩), filter_bag_inter hsub]
  rw [harg] at hle
  exact hle

/-- `α = kk`, or `α` is the size of some `(t₁, t₂)`-adhesion. -/
lemma slAlpha_cases {D : TreeDecomp} (hT : D.tree.IsTree) {n : ℕ}
    (hsub : ∀ t, D.bag t ⊆ Finset.range n) (kk : ℕ) (t₁ t₂ : Fin D.k) :
    D.slAlpha n kk t₁ t₂ = kk ∨
      ∃ S, D.IsPathAdhesion t₁ t₂ S ∧ S.card = D.slAlpha n kk t₁ t₂ := by
  rcases mnr2_cases (D.slAlArg n kk t₁ t₂) kk D.k D.k with h | ⟨x, hx, y, hy, h⟩
  · exact Or.inl h
  · unfold slAlpha
    rw [h]
    unfold slAlArg
    split_ifs with hc
    · right
      refine ⟨D.bag x ∩ D.bag y, (D.isPathAdhesion_iff hT t₁ t₂ _).mpr
        ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_, rfl⟩, by rw [filter_bag_inter hsub]⟩
      · have := hc.1
        rw [show x = ((⟨x, hx⟩ : Fin D.k) : ℕ) from rfl, show y = ((⟨y, hy⟩ : Fin D.k) : ℕ) from rfl,
          D.tdist_fin] at this
        exact SimpleGraph.dist_eq_one_iff_adj.mp this
      · have := hc.2
        rw [show x = ((⟨x, hx⟩ : Fin D.k) : ℕ) from rfl, show y = ((⟨y, hy⟩ : Fin D.k) : ℕ) from rfl,
          D.tdist_fin, D.tdist_fin, D.tdist_fin] at this
        exact this
    · exact Or.inl rfl

end TreeDecomp

open TreeDecomp

/-! ## Counting a common part of two bags -/

lemma card_filter_range_succ (P : ℕ → Prop) [DecidablePred P] (v : ℕ) :
    ((Finset.range (v + 1)).filter P).card =
      ((Finset.range v).filter P).card + if P v then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- `slInter` counts the vertices `v < n` in `bag(x) ∩ bag(y)`. -/
wram_def slInter (bm, n, x, y) {
  cnt := 0
  for v in 0 .. n {
    if mem[bm + x * n + v] == 1 {
      if mem[bm + y * n + v] == 1 {
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

/-- `slInter` returns `|{v < n : v ∈ bag(x) ∩ bag(y)}|`. -/
def slInterSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × ℕ) where
  pre := fun (D, n, x, y) args => ⨆ (bm : ℕ),
    ⌜args = [bm, n, x, y] ∧ x < D.k ∧ y < D.k ∧ D.k * n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n)
  post := fun (D, n, x, y) args r => ⨆ (bm : ℕ),
    ⌜args = [bm, n, x, y] ∧
      r = ((Finset.range n).filter fun v => v ∈ D.bag x ∧ v ∈ D.bag y).card⌝ *
    Assn.list bm (D.slBM n)

theorem slInter_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slInter) :
    Meets w p f ((slInterSpec w).withCost fun x _ => 40 * x.2.1 + 20) := by
  sep_enter ⟨D, n, x, y⟩ with hx hy hw hw1
  sep_step
  sep_for fun v => ⟨[bm, n, x, y, ((Finset.range v).filter fun u => u ∈ D.bag x ∧
      u ∈ D.bag y).card, v], v ≤ n, 30 * (n - v) + 5, [Assn.list bm (D.slBM n)]⟩
  · have hl1 : x * n + v < (D.slBM n).length := by rw [length_slBM]; wr_nlinarith
    have hl2 : y * n + v < (D.slBM n).length := by rw [length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n hx hhi hl1
    have e2 := D.getElem_slBM n hy hhi hl2
    have hcv : ((Finset.range v).filter fun u => u ∈ D.bag x ∧ u ∈ D.bag y).card ≤ v := by
      simpa using Finset.card_filter_le (Finset.range v) _
    have hnw : n < 2 ^ w := by
      rcases Nat.eq_zero_or_pos D.k with h0 | h0
      · wr_omega
      · wr_nlinarith
    rw [card_filter_range_succ]
    sep_step
    · rw [e1] at hcond
      have hvx : v ∈ D.bag x := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      sep_step
      · rw [e2] at hcond_1
        have hvy : v ∈ D.bag y := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact absurd hcond_1 (by norm_num)
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hvx, hvy⟩)]
        sep_run
      · rw [e2] at hcond_1
        have hvy : v ∉ D.bag y := by
          intro h; rw [ite_eq_left h] at hcond_1; exact hcond_1 rfl
        rw [ite_eq_right (fun h => hvy h.2), Nat.add_zero]
        sep_run
    · rw [e1] at hcond
      have hvx : v ∉ D.bag x := by
        intro h; rw [ite_eq_left h] at hcond; exact hcond rfl
      rw [ite_eq_right (fun h => hvx h.1), Nat.add_zero]
      sep_run
  · sep_run

/-! ## The minimum `α` -/

/-- **The least `(t₁, t₂)`-adhesion**, capped at `kk`: the minimum of
`|bag(x) ∩ bag(y)|` over the pairs `(x, y)` with `dist(x, y) = 1` and
`dist(t₁, x) + 1 + dist(y, t₂) = dist(t₁, t₂)`. -/
wram_def slAlphaP (it : ℕ) (bm, dm, n, K, t1, t2, kk) {
  dd := mem[dm + t1 * K + t2]
  cur := kk
  c := 0
  for x in 0 .. K {
    for y in 0 .. K {
      if mem[dm + x * K + y] == 1 {
        if mem[dm + t1 * K + x] + 1 + mem[dm + y * K + t2] == dd {
          c := it(bm, n, x, y)
          if c < cur {
            cur := c
          }
        }
      }
    }
  }
  return cur
}

/-- `slAlphaP` returns `α = slAlpha D n kk t₁ t₂`. -/
def slAlphaSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (D, n, kk, t₁, t₂) args => ⨆ (bm : ℕ) (dm : ℕ),
    ⌜args = [bm, dm, n, D.k, t₁, t₂, kk] ∧ D.tree.IsTree ∧ t₁ < D.k ∧ t₂ < D.k ∧
      SlFits w D.k n⌝ * Assn.list bm (D.slBM n) * Assn.list dm D.slDM
  post := fun (D, n, kk, t₁, t₂) args r => ⨆ (bm : ℕ) (dm : ℕ),
    ⌜args = [bm, dm, n, D.k, t₁, t₂, kk] ∧ r = D.slAlpha n kk t₁ t₂⌝ *
    Assn.list bm (D.slBM n) * Assn.list dm D.slDM

/-- The cost of `slAlphaP`: `|V(T)|²` runs of `slInter`. -/
def slAlphaCost (K n : ℕ) : ℕ := ((40 * n + 80) * K + 30) * K + 60

/-- One step of the minimum when the pair counts. -/
lemma mnr_slAlArg_pos {D : TreeDecomp} {n kk t₁ t₂ x y c : ℕ}
    (hc : D.tdist x y = 1 ∧ D.tdist t₁ x + 1 + D.tdist y t₂ = D.tdist t₁ t₂) :
    mnr (D.slAlArg n kk t₁ t₂ x) c (y + 1) = min (mnr (D.slAlArg n kk t₁ t₂ x) c y)
      ((Finset.range n).filter fun v => v ∈ D.bag x ∧ v ∈ D.bag y).card := by
  rw [mnr_succ]
  unfold slAlArg
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]

/-- One step of the minimum when the pair does not count. -/
lemma mnr_slAlArg_neg {D : TreeDecomp} {n kk t₁ t₂ x y c : ℕ} (hck : c ≤ kk)
    (hc : ¬ (D.tdist x y = 1 ∧ D.tdist t₁ x + 1 + D.tdist y t₂ = D.tdist t₁ t₂)) :
    mnr (D.slAlArg n kk t₁ t₂ x) c (y + 1) = mnr (D.slAlArg n kk t₁ t₂ x) c y := by
  rw [mnr_succ]
  unfold slAlArg
  rw [ite_eq_right hc]
  exact min_eq_left (le_trans (mnr_le_c _ _ _) hck)

theorem slAlphaP_meets {w : ℕ} {p : Program} {f it : ℕ} (hp : p.procs[f]? = some (slAlphaP it))
    (hit : Meets w p it ((slInterSpec w).withCost fun x _ => 40 * x.2.1 + 20)) :
    Meets w p f ((slAlphaSpec w).withCost fun x _ => slAlphaCost x.1.k x.2.1) := by
  sep_enter ⟨D, n, kk, t₁, t₂⟩ with hT ht₁ ht₂ hw
  have hKn := hw.mul_n
  have hKK := hw.mul_K
  have hK0 : 0 < D.k := by wr_omega
  have hl0 : t₁ * D.k + t₂ < D.slDM.length := by rw [length_slDM]; wr_nlinarith
  have e0 := D.getElem_slDM ht₁ ht₂ hl0
  sep_step
  rw [e0] at hdd
  subst hdd
  sep_step
  sep_step
  sep_for (fun x (q : ℕ × ℕ) => ⟨[bm, dm, n, D.k, t₁, t₂, kk, D.tdist t₁ t₂,
      mnr2 (D.slAlArg n kk t₁ t₂) kk D.k x, q.1, x, q.2], x ≤ D.k,
      ((40 * n + 80) * D.k + 15) * (D.k - x) + 10,
    [Assn.list bm (D.slBM n), Assn.list dm D.slDM]⟩) with ⟨c, yv⟩
  · have hmc : mnr2 (D.slAlArg n kk t₁ t₂) kk D.k x ≤ kk := mnr2_le_c _ _ _ _
    sep_for (fun y (c : ℕ) => ⟨[bm, dm, n, D.k, t₁, t₂, kk, D.tdist t₁ t₂,
        mnr (D.slAlArg n kk t₁ t₂ x) (mnr2 (D.slAlArg n kk t₁ t₂) kk D.k x) y, c, x, y],
        y ≤ D.k, (40 * n + 70) * (D.k - y) + ((40 * n + 80) * D.k + 15) * (D.k - (x + 1)) + 15,
      [Assn.list bm (D.slBM n), Assn.list dm D.slDM]⟩) with c
    · have hm1 : mnr (D.slAlArg n kk t₁ t₂ x) (mnr2 (D.slAlArg n kk t₁ t₂) kk D.k x) y ≤ kk :=
        le_trans (mnr_le_c _ _ _) hmc
      have hl1 : x * D.k + y < D.slDM.length := by rw [length_slDM]; wr_nlinarith
      have hl2 : t₁ * D.k + x < D.slDM.length := by rw [length_slDM]; wr_nlinarith
      have hl3 : y * D.k + t₂ < D.slDM.length := by rw [length_slDM]; wr_nlinarith
      have hx' : x < D.k := by wr_omega
      have hy' : y < D.k := by wr_omega
      have e1 := D.getElem_slDM hx' hy' hl1
      have e2 := D.getElem_slDM ht₁ hx' hl2
      have e3 := D.getElem_slDM hy' ht₂ hl3
      have d2 := D.tdist_lt hT t₁ x hK0
      have d3 := D.tdist_lt hT y t₂ hK0
      have hsum : D.slDM[t₁ * D.k + x] + 1 < 2 ^ w := by rw [e2]; wr_omega
      have hsum2 : D.slDM[t₁ * D.k + x] + 1 + D.slDM[y * D.k + t₂] < 2 ^ w := by
        have : D.k + D.k < 2 ^ w := by wr_nlinarith
        rw [e2, e3]; wr_omega
      sep_step
      · rw [e1] at hcond
        sep_step
        · rw [e2, e3] at hcond_1
          have hpos := mnr_slAlArg_pos (n := n) (kk := kk)
            (c := mnr2 (D.slAlArg n kk t₁ t₂) kk D.k x) ⟨hcond, hcond_1⟩
          sep_step from (D, n, x, y)
          rw [← hc_1] at hpos
          sep_step
          · rw [hpos, min_eq_right hcond_2.le]
            sep_run
          · rw [hpos, min_eq_left hcond_2]
            sep_run
        · rw [e2, e3] at hcond_1
          rw [mnr_slAlArg_neg hmc (fun h => hcond_1 h.2)]
          sep_run
      · rw [e1] at hcond
        rw [mnr_slAlArg_neg hmc (fun h => hcond h.1)]
        sep_run
  · sep_run
  · unfold slAlphaCost; simp only [Nat.sub_zero]; push_cast; ring_nf; wr_omega

end MinorDecomp
