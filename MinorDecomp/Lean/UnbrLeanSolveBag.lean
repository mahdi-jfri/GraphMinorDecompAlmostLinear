module

public import MinorDecomp.Lean.UnbrLeanSolveMath
public import MinorDecomp.Lean.SmallLeanBig
import MinorDecomp.Wram.FastArithHook

/-!
# Writing out the bags of Lemma 15.13

Main Lemma 4.9 writes each decomposition of Lemma 15.13 as lists. `mlBagOut` writes the bag of one
node `t`: it reads the row `t` of the table of bag marks `slBM`, and writes the vertices `φ[v]` of
the marked `v`, in increasing order of `v`, after a cell with their number (`encList`). Then
`mlBagsOut` does this for every node, one bag after the other. Each costs `O(n)` per node.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The bag of node `t`, as vertices of `G`: `φ[v]` for the vertices `v < n` of `bag(t)`. -/
def mlBag (D : TreeDecomp) (n t : ℕ) (φ : List ℕ) : List ℕ :=
  (D.sortedBag n t).map fun v => φ.getD v 0

lemma length_mlBag_le (D : TreeDecomp) (n t : ℕ) (φ : List ℕ) : (mlBag D n t φ).length ≤ n := by
  unfold mlBag TreeDecomp.sortedBag
  simpa using List.length_filter_le _ (List.range n)

lemma set_append_zeros (pm : List ℕ) (x r : ℕ) (hr : 0 < r) :
    (pm ++ List.replicate r 0).set pm.length x = (pm ++ [x]) ++ List.replicate (r - 1) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by wr_omega⟩
  rw [List.set_append_right _ _ (by simp), Nat.sub_self, List.replicate_succ, List.set_cons_zero]
  simp

/-- Write the bag of node `t`, mapped by `φ` (at `ph`), at `ob` with its length first. -/
wram_def mlBagOut (bm, n, t, ph, ob) {
  c := 0
  for v in 0 .. n {
    if mem[bm + t * n + v] == 1 {
      mem[ob + 1 + c] := mem[ph + v]
      c := c + 1
    }
  }
  mem[ob] := c
  return c + 1
}

/-- The spec of `mlBagOut` on `(D, n, t, φ, L)`: the area at `ob` has `L ≥ n + 1` zeros, and gets
`encList (mlBag D n t φ)` in front. The result is the number of cells written. -/
def mlBagOutSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (D, n, t, φ, L) args => ⨆ (bm : ℕ) (ph : ℕ) (ob : ℕ),
    ⌜args = [bm, n, t, ph, ob] ∧ t < D.k ∧ φ.length = n ∧ n + 1 ≤ L ∧ D.k * n < 2 ^ w ∧
      ob + L < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list ph φ * Assn.list ob (List.replicate L 0)
  post := fun (D, n, t, φ, L) args r => ⨆ (bm : ℕ) (ph : ℕ) (ob : ℕ),
    ⌜args = [bm, n, t, ph, ob] ∧ r = (mlBag D n t φ).length + 1⌝ *
      Assn.list bm (D.slBM n) * Assn.list ph φ *
      Assn.list ob (encList (mlBag D n t φ) ++
        List.replicate (L - ((mlBag D n t φ).length + 1)) 0)

lemma sortedBag_succ (D : TreeDecomp) (v t : ℕ) :
    D.sortedBag (v + 1) t = D.sortedBag v t ++ (if v ∈ D.bag t then [v] else []) := by
  unfold TreeDecomp.sortedBag
  rw [List.range_succ, List.filter_append]
  split_ifs with h <;> simp [h]

theorem mlBagOut_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlBagOut) :
    Meets w p f ((mlBagOutSpec w).withCost fun x _ => 40 * x.2.1 + 30) := by
  sep_enter ⟨D, n, t, φ, L⟩ with ht hφ hL hw hwo
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.list ob (List.replicate L 0) =
    Assn.list ob (0 :: (mlBag D 0 t φ ++ List.replicate (L - 1 - (mlBag D 0 t φ).length) 0)) by
      simp only [mlBag, TreeDecomp.sortedBag, List.range_zero, List.filter_nil, List.map_nil,
        List.length_nil, List.nil_append, Nat.sub_zero]
      rw [← List.replicate_succ, show L - 1 + 1 = L by wr_omega])
  sep_step
  sep_for fun v => ⟨[bm, n, t, ph, ob, (mlBag D v t φ).length, v], v ≤ n, 30 * (n - v) + 10,
    [Assn.list bm (D.slBM n), Assn.list ph φ,
      Assn.list ob (0 :: (mlBag D v t φ ++
        List.replicate (L - 1 - (mlBag D v t φ).length) 0))]⟩
  · have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hhi hl1
    have hcv : (mlBag D v t φ).length ≤ v := by
      unfold mlBag TreeDecomp.sortedBag; simpa using List.length_filter_le _ (List.range v)
    have hφv : v < φ.length := by wr_omega
    sep_step
    · rw [e1] at hcond
      have hvt : v ∈ D.bag t := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      have hnext : mlBag D (v + 1) t φ = mlBag D v t φ ++ [φ.getD v 0] := by
        rw [mlBag, sortedBag_succ, ite_eq_left_of_eq_true _ _ (eq_true hvt)]; simp [mlBag]
      have hxl : 1 + (mlBag D v t φ).length <
          (0 :: (mlBag D v t φ ++ List.replicate (L - 1 - (mlBag D v t φ).length) 0)).length := by
        simp; wr_omega
      sep_step
      sep_step
      rw [hnext]
      have hset : (0 :: (mlBag D v t φ ++ List.replicate (L - 1 - (mlBag D v t φ).length) 0)).set
          ((mlBag D v t φ).length + 1) φ[v] = 0 :: ((mlBag D v t φ ++ [φ.getD v 0]) ++
            List.replicate (L - 1 - (mlBag D v t φ ++ [φ.getD v 0]).length) 0) := by
        rw [List.set_cons_succ, set_append_zeros _ _ _ (by wr_omega), List.getD_eq_getElem _ _ hφv]
        simp only [List.length_append, List.length_singleton]
        congr 3
      rw [hset]
    · rw [e1] at hcond
      have hvt : v ∉ D.bag t := by
        intro h; rw [ite_eq_left h] at hcond; exact hcond rfl
      have hnext : mlBag D (v + 1) t φ = mlBag D v t φ := by
        rw [mlBag, sortedBag_succ, ite_eq_right hvt]; simp [mlBag]
      rw [hnext]
      sep_run
  · have hcn : (mlBag D n t φ).length ≤ n := length_mlBag_le D n t φ
    sep_step
    sep_run
    rw [List.set_cons_zero, encList, List.cons_append,
      show L - 1 - (mlBag D n t φ).length = L - ((mlBag D n t φ).length + 1) by wr_omega]


/-! ## All the bags -/

/-- The bags of the nodes `0, …, t - 1`, each written with its length first. -/
def mlBagsPre (D : TreeDecomp) (n : ℕ) (φ : List ℕ) (t : ℕ) : List ℕ :=
  (List.range t).flatMap fun u => encList (mlBag D n u φ)

lemma mlBagsPre_succ (D : TreeDecomp) (n : ℕ) (φ : List ℕ) (t : ℕ) :
    mlBagsPre D n φ (t + 1) = mlBagsPre D n φ t ++ encList (mlBag D n t φ) := by
  simp [mlBagsPre, List.range_succ, List.flatMap_append]

lemma length_mlBagsPre_le (D : TreeDecomp) (n : ℕ) (φ : List ℕ) (t : ℕ) :
    (mlBagsPre D n φ t).length ≤ t * (n + 1) := by
  induction t with
  | zero => simp [mlBagsPre]
  | succ t ih =>
    rw [mlBagsPre_succ, List.length_append, encList, List.length_cons]
    have := length_mlBag_le D n t φ
    rw [Nat.succ_mul]; wr_omega

/-- Write the bags of all nodes, one after the other. -/
wram_def mlBagsOut (bo : ℕ) (bm, n, K, ph, ob) {
  p := 0
  for t in 0 .. K {
    c := bo(bm, n, t, ph, ob + p)
    p := p + c
    c := 0
  }
  return p
}

/-- The spec of `mlBagsOut` on `(D, n, φ, L)`: the area at `ob` has `L ≥ |V(T)| (n + 1)` zeros, and
gets the bags of all nodes in front. The result is the number of cells written. -/
def mlBagsOutSpec (w : ℕ) : Spec (TreeDecomp × ℕ × List ℕ × ℕ) where
  pre := fun (D, n, φ, L) args => ⨆ (bm : ℕ) (ph : ℕ) (ob : ℕ),
    ⌜args = [bm, n, D.k, ph, ob] ∧ φ.length = n ∧ D.k * (n + 1) ≤ L ∧ D.k * n < 2 ^ w ∧
      ob + L < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list ph φ * Assn.list ob (List.replicate L 0)
  post := fun (D, n, φ, L) args r => ⨆ (bm : ℕ) (ph : ℕ) (ob : ℕ),
    ⌜args = [bm, n, D.k, ph, ob] ∧ r = (mlBagsPre D n φ D.k).length⌝ *
      Assn.list bm (D.slBM n) * Assn.list ph φ *
      Assn.list ob (mlBagsPre D n φ D.k ++
        List.replicate (L - (mlBagsPre D n φ D.k).length) 0)

theorem mlBagsOut_meets {w : ℕ} {p : Program} {f bo : ℕ} (hp : p.procs[f]? = some (mlBagsOut bo))
    (hbo : Meets w p bo ((mlBagOutSpec w).withCost fun x _ => 40 * x.2.1 + 30)) :
    Meets w p f ((mlBagsOutSpec w).withCost fun x _ => x.1.k * (40 * x.2.1 + 70) + 30) := by
  sep_enter ⟨D, n, φ, L⟩ with hφ hL hw hwo hw1
  sep_apply (show Assn.list ob (List.replicate L 0) =
    Assn.list ob (mlBagsPre D n φ 0 ++ List.replicate (L - (mlBagsPre D n φ 0).length) 0) by
      simp [mlBagsPre])
  sep_step
  sep_for fun t => ⟨[bm, n, D.k, ph, ob, (mlBagsPre D n φ t).length, t, 0], t ≤ D.k,
    (40 * n + 60) * (D.k - t) + 10,
    [Assn.list bm (D.slBM n), Assn.list ph φ,
      Assn.list ob (mlBagsPre D n φ t ++ List.replicate (L - (mlBagsPre D n φ t).length) 0)]⟩
  · have hle := length_mlBagsPre_le D n φ t
    have hle1 := length_mlBagsPre_le D n φ (t + 1)
    have hmul : (t + 1) * (n + 1) ≤ D.k * (n + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    have hexp : (t + 1) * (n + 1) = t * (n + 1) + (n + 1) := by ring
    have hc : (40 * n + 60) * (D.k - t) = (40 * n + 60) * (D.k - (t + 1)) + (40 * n + 60) := by
      rw [show D.k - t = D.k - (t + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_apply (Assn.list_append ob (mlBagsPre D n φ t)
      (List.replicate (L - (mlBagsPre D n φ t).length) 0))
    sep_step from ((D, n, t, φ, L - (mlBagsPre D n φ t).length) :
      TreeDecomp × ℕ × ℕ × List ℕ × ℕ)
    sep_apply (Assn.list_append ob (mlBagsPre D n φ t) (encList (mlBag D n t φ) ++
      List.replicate (L - (mlBagsPre D n φ t).length - ((mlBag D n t φ).length + 1)) 0)).symm
    sep_step
    sep_step
    all_goals first
      | (rw [mlBagsPre_succ, List.append_assoc]; congr 2; simp [encList]; wr_omega)
      | (have := length_mlBag_le D n t φ
         rw [mlBagsPre_succ, List.length_append, encList, List.length_cons]; wr_omega)
      | (have := length_mlBag_le D n t φ; wr_omega)
  · sep_step

end MinorDecomp
