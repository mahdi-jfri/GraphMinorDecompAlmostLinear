module

public import MinorDecomp.Lean.UnbrLeanLeafMath
public import MinorDecomp.Lean.UnbrLeanSolveEdge
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Building the graph of a leaf (Main Lemma 4.9)

The programs that write `(mlLeafGraph N Y R).encode` for the list `Y` of a leaf: `mlHas` scans an
adjacency list for a vertex, `mlTestP` computes `mlTest`, `mlLeafRow` writes the edges of one row,
and `mlLeafG` writes the whole graph. With the degree bound of `ml_nbr_length_le` the cost is
`O(c³)` for a leaf of `c` vertices.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Membership in an adjacency list -/

/-- Return `1` when `v` is in the adjacency list of `u`, and `0` otherwise. -/
wram_def mlHas (o, nb, u, v) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  r := 0
  for j in lo .. hi {
    if mem[nb + j] == v {
      r := 1
    }
  }
  return r
}

/-- The spec of `mlHas` on `(n, N, u, v)`. -/
def mlHasSpec : Spec (ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (n, N, u, v) args => ⨆ (o : ℕ) (nb : ℕ),
    ⌜args = [o, nb, u, v] ∧ u < n⌝ * Assn.adj o nb n N
  post := fun (n, N, u, v) args r => ⨆ (o : ℕ) (nb : ℕ),
    ⌜args = [o, nb, u, v] ∧ r = if v ∈ N u then 1 else 0⌝ * Assn.adj o nb n N

theorem mlHas_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlHas) :
    Meets w p f (mlHasSpec.withCost fun x _ => 30 * (x.2.1 x.2.2.1).length + 40) := by
  sep_enter ⟨n, N, u, v⟩ with hu
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[u]'(by wr_omega) = start N u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[u + 1]'(by wr_omega) = start N u + (N u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  sep_step
  sep_for fun j => ⟨[o, nb, u, v, start N u, start N u + (N u).length,
      if v ∈ (N u).take (j - start N u) then 1 else 0, j], start N u ≤ j,
    20 * (start N u + (N u).length - j) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N u + r := ⟨j - start N u, by wr_omega⟩
    have hr : r < (N u).length := by wr_omega
    have hlt := length_targets n N
    have hsu := start_succ N u
    have hsn := start_mono N (show u + 1 ≤ n by wr_omega)
    have hTg : (targets n N)[start N u + r]'(by wr_omega) = (N u)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr, List.getD_eq_getElem _ _ hr]
    have htake : (N u).take (start N u + r + 1 - start N u) = (N u).take r ++ [(N u)[r]] := by
      rw [show start N u + r + 1 - start N u = r + 1 by wr_omega, List.take_add_one,
        List.getElem?_eq_getElem hr]
      rfl
    rw [Nat.add_sub_cancel_left]
    rw [htake]
    sep_step
    · rw [hTg] at hcond
      have hm : v ∈ (N u).take r ++ [(N u)[r]] := List.mem_append_right _ (by simp [hcond])
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      sep_run
    · rw [hTg] at hcond
      have hiff : v ∈ (N u).take r ++ [(N u)[r]] ↔ v ∈ (N u).take r := by
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.resolve_right fun h' => hcond h'.symm, Or.inl⟩
      simp only [hiff]
      sep_run
  · rw [show start N u + (N u).length - start N u = (N u).length by wr_omega, List.take_length]
    sep_apply (adj_eq o nb n N)
    sep_step

/-! ## The test of a pair of positions -/

/-- Return `1` when the pair of positions `(a, b)` of the leaf list passes `mlTest`. -/
wram_def mlTestP (hs : ℕ) (ys, xm, o, nb, a, b) {
  ya := mem[ys + a]
  yb := mem[ys + b]
  t := 0
  if mem[xm + ya] == 1 {
    if mem[xm + yb] == 1 {
      t := 1
    } else {
      t := hs(o, nb, yb, ya)
    }
  } else {
    t := hs(o, nb, ya, yb)
  }
  return t
}

/-- The argument of the programs of the leaf graph: the graph `G` (for its number of vertices),
its adjacency lists `N`, the leaf list `Y`, the root bag `R`, and the length `L` of the output
area. -/
structure MlLeafArg where
  n : ℕ
  N : ℕ → List ℕ
  Y : List ℕ
  R : Finset ℕ
  L : ℕ

/-- The facts on the leaf list: its vertices are below `n`, and a vertex not in `R` has at most
`|Y|` neighbours (`ml_nbr_length_le`). -/
def MlLeafFacts (x : MlLeafArg) : Prop :=
  (∀ v ∈ x.Y, v < x.n) ∧
    ∀ u < x.Y.length, x.Y.getD u 0 ∉ x.R → (x.N (x.Y.getD u 0)).length ≤ x.Y.length

/-- The spec of `mlTestP` on `(x, a, b)`. -/
def mlTestPSpec (w : ℕ) : Spec (MlLeafArg × ℕ × ℕ) where
  pre := fun (x, a, b) args => ⨆ (ys : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ),
    ⌜args = [ys, xm, o, nb, a, b] ∧ a < x.Y.length ∧ b < x.Y.length ∧ MlLeafFacts x ∧
      1 < 2 ^ w⌝ *
      Assn.list ys x.Y * Assn.list xm (wsMarks x.n x.R) * Assn.adj o nb x.n x.N
  post := fun (x, a, b) args r => ⨆ (ys : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ),
    ⌜args = [ys, xm, o, nb, a, b] ∧ r = if mlTest x.N x.Y x.R a b then 1 else 0⌝ *
      Assn.list ys x.Y * Assn.list xm (wsMarks x.n x.R) * Assn.adj o nb x.n x.N

theorem mlTestP_meets {w : ℕ} {p : Program} {f hs : ℕ} (hp : p.procs[f]? = some (mlTestP hs))
    (hhs : Meets w p hs (mlHasSpec.withCost fun x _ => 30 * (x.2.1 x.2.2.1).length + 40)) :
    Meets w p f ((mlTestPSpec w).withCost fun x _ => 30 * x.1.Y.length + 90) := by
  sep_enter ⟨x, a, b⟩ with ha hb hF hw1
  obtain ⟨hYn, hdeg⟩ := hF
  have hga : x.Y.getD a 0 = x.Y[a] := List.getD_eq_getElem _ _ ha
  have hgb : x.Y.getD b 0 = x.Y[b] := List.getD_eq_getElem _ _ hb
  have hya : x.Y[a] < x.n := hYn _ (List.getElem_mem ha)
  have hyb : x.Y[b] < x.n := hYn _ (List.getElem_mem hb)
  have hma : x.Y[a] < (wsMarks x.n x.R).length := by rw [length_wsMarks]; exact hya
  have hmb : x.Y[b] < (wsMarks x.n x.R).length := by rw [length_wsMarks]; exact hyb
  have ema : (wsMarks x.n x.R)[x.Y[a]] = if x.Y[a] ∈ x.R then 1 else 0 := by simp [wsMarks]
  have emb : (wsMarks x.n x.R)[x.Y[b]] = if x.Y[b] ∈ x.R then 1 else 0 := by simp [wsMarks]
  sep_step
  sep_step
  subst hya_1 hyb_1
  sep_step
  sep_step
  · rw [ema] at hcond
    have hA : x.Y[a] ∈ x.R := by
      by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
    sep_step
    · rw [emb] at hcond_1
      have hB : x.Y[b] ∈ x.R := by
        by_contra h; rw [ite_eq_right h] at hcond_1; exact absurd hcond_1 (by norm_num)
      have ht : mlTest x.N x.Y x.R a b = true := by
        unfold mlTest
        rw [hga, hgb, ite_eq_left_of_eq_true _ _ (eq_true hA),
          ite_eq_left_of_eq_true _ _ (eq_true hB)]
      sep_step
      sep_step
    · rw [emb] at hcond_1
      have hB : x.Y[b] ∉ x.R := by
        intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond_1; exact hcond_1 rfl
      have hd := hdeg b hb (by rw [hgb]; exact hB)
      rw [hgb] at hd
      have ht : (mlTest x.N x.Y x.R a b = true) ↔ x.Y[a] ∈ x.N x.Y[b] := by
        unfold mlTest
        rw [hga, hgb, ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right hB]
        simp
      sep_step from ((x.n, x.N, x.Y[b], x.Y[a]) : ℕ × (ℕ → List ℕ) × ℕ × ℕ)
      sep_step
  · rw [ema] at hcond
    have hA : x.Y[a] ∉ x.R := by
      intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond; exact hcond rfl
    have hd := hdeg a ha (by rw [hga]; exact hA)
    rw [hga] at hd
    have ht : (mlTest x.N x.Y x.R a b = true) ↔ x.Y[b] ∈ x.N x.Y[a] := by
      unfold mlTest
      rw [hga, hgb, ite_eq_right hA]
      simp
    sep_step from ((x.n, x.N, x.Y[a], x.Y[b]) : ℕ × (ℕ → List ℕ) × ℕ × ℕ)
    sep_step

/-! ## One row of the leaf graph -/

lemma edgeCells_append_pair (E : List (ℕ × ℕ)) (a b : ℕ) :
    edgeCells (E ++ [(a, b)]) = edgeCells E ++ [a, b] := by
  simp [edgeCells, List.flatMap_append]

/-- Write the edges `(a, b)` with `a < b < c` of the leaf graph, in increasing order of `b`. -/
wram_def mlLeafRow (tp : ℕ) (ys, xm, o, nb, a, c, oe) {
  q := 0
  for b in 0 .. c {
    if a < b {
      t := tp(ys, xm, o, nb, a, b)
      if t == 1 {
        mem[oe + q + q] := a
        mem[oe + q + q + 1] := b
        q := q + 1
      }
      t := 0
    }
  }
  return q
}

/-- The spec of `mlLeafRow` on `(x, a, L)`: the area at `oe` has `L ≥ 2 |Y|` zeros, and gets the
cells of the edges of row `a` in front. The result is their number. -/
def mlLeafRowSpec (w : ℕ) : Spec (MlLeafArg × ℕ × ℕ) where
  pre := fun (x, a, L) args => ⨆ (ys : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (oe : ℕ),
    ⌜args = [ys, xm, o, nb, a, x.Y.length, oe] ∧ a < x.Y.length ∧ 2 * x.Y.length ≤ L ∧
      MlLeafFacts x ∧ oe + L < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ys x.Y * Assn.list xm (wsMarks x.n x.R) * Assn.adj o nb x.n x.N *
      Assn.list oe (List.replicate L 0)
  post := fun (x, a, L) args r => ⨆ (ys : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (oe : ℕ),
    ⌜args = [ys, xm, o, nb, a, x.Y.length, oe] ∧
      r = (mlRowE x.N x.Y x.R a x.Y.length).length⌝ *
      Assn.list ys x.Y * Assn.list xm (wsMarks x.n x.R) * Assn.adj o nb x.n x.N *
      Assn.list oe (edgeCells (mlRowE x.N x.Y x.R a x.Y.length) ++
        List.replicate (L - 2 * (mlRowE x.N x.Y x.R a x.Y.length).length) 0)

theorem mlLeafRow_meets {w : ℕ} {p : Program} {f tp : ℕ} (hp : p.procs[f]? = some (mlLeafRow tp))
    (htp : Meets w p tp ((mlTestPSpec w).withCost fun x _ => 30 * x.1.Y.length + 90)) :
    Meets w p f ((mlLeafRowSpec w).withCost fun x _ =>
      x.1.Y.length * (30 * x.1.Y.length + 150) + 30) := by
  sep_enter ⟨x, a, L⟩ with ha hL hF hwo hw1
  sep_apply (show Assn.list oe (List.replicate L 0) =
    Assn.list oe (edgeCells (mlRowE x.N x.Y x.R a 0) ++
      List.replicate (L - 2 * (mlRowE x.N x.Y x.R a 0).length) 0) by simp [mlRowE, edgeCells])
  sep_step
  sep_for fun b => ⟨[ys, xm, o, nb, a, x.Y.length, oe, (mlRowE x.N x.Y x.R a b).length, b, 0],
    b ≤ x.Y.length, (30 * x.Y.length + 140) * (x.Y.length - b) + 10,
    [Assn.list ys x.Y, Assn.list xm (wsMarks x.n x.R), Assn.adj o nb x.n x.N,
      Assn.list oe (edgeCells (mlRowE x.N x.Y x.R a b) ++
        List.replicate (L - 2 * (mlRowE x.N x.Y x.R a b).length) 0)]⟩
  · have hle := length_mlRowE_le x.N x.Y x.R a b
    have hc : (30 * x.Y.length + 140) * (x.Y.length - b) =
        (30 * x.Y.length + 140) * (x.Y.length - (b + 1)) + (30 * x.Y.length + 140) := by
      rw [show x.Y.length - b = x.Y.length - (b + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_step
    · sep_step from ((x, a, b) : MlLeafArg × ℕ × ℕ)
      subst ht
      sep_step
      · have hT : mlTest x.N x.Y x.R a b = true := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact absurd hcond_1 (by norm_num)
        have hnext : mlRowE x.N x.Y x.R a (b + 1) = mlRowE x.N x.Y x.R a b ++ [(a, b)] := by
          rw [mlRowE_succ, ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond, hT⟩)]
        have hlen : 2 * (mlRowE x.N x.Y x.R a b).length + 2 ≤ L := by wr_omega
        have hxl0 : (mlRowE x.N x.Y x.R a b).length + (mlRowE x.N x.Y x.R a b).length <
            (edgeCells (mlRowE x.N x.Y x.R a b) ++
              List.replicate (L - 2 * (mlRowE x.N x.Y x.R a b).length) 0).length := by
          simp [length_edgeCells]; wr_omega
        have hxl1 : (mlRowE x.N x.Y x.R a b).length + (mlRowE x.N x.Y x.R a b).length + 1 <
            ((edgeCells (mlRowE x.N x.Y x.R a b) ++
              List.replicate (L - 2 * (mlRowE x.N x.Y x.R a b).length) 0).set
                ((mlRowE x.N x.Y x.R a b).length + (mlRowE x.N x.Y x.R a b).length) a).length := by
          simp [length_edgeCells]; wr_omega
        sep_step
        sep_step
        sep_step
        sep_step
        have hlc : (mlRowE x.N x.Y x.R a b).length + (mlRowE x.N x.Y x.R a b).length =
            (edgeCells (mlRowE x.N x.Y x.R a b)).length := by rw [length_edgeCells]; wr_omega
        rw [hlc, set_two_zeros _ _ _ _ (by wr_omega), hnext, edgeCells_append_pair]
        sep_run
        all_goals rw [List.length_append, List.length_singleton,
          show L - 2 * (mlRowE x.N x.Y x.R a b).length - 2 =
            L - 2 * ((mlRowE x.N x.Y x.R a b).length + 1) by wr_omega]
      · have hT : ¬ mlTest x.N x.Y x.R a b = true := by
          intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond_1; exact hcond_1 rfl
        have hnext : mlRowE x.N x.Y x.R a (b + 1) = mlRowE x.N x.Y x.R a b := by
          rw [mlRowE_succ, ite_eq_right (fun h => hT h.2)]; simp
        rw [hnext]
        sep_run
    · have hnext : mlRowE x.N x.Y x.R a (b + 1) = mlRowE x.N x.Y x.R a b := by
        rw [mlRowE_succ, ite_eq_right (fun h => absurd h.1 (by wr_omega))]; simp
      rw [hnext]
      sep_run
  · sep_step

/-! ## The whole leaf graph -/

lemma edgeCells_append' (E F : List (ℕ × ℕ)) : edgeCells (E ++ F) = edgeCells E ++ edgeCells F := by
  simp [edgeCells, List.flatMap_append]

/-- Write the graph of the leaf at `ge`: its number of vertices `c = |Y|`, its number of edges,
then its edges row by row. -/
wram_def mlLeafG (lr : ℕ) (ys, xm, o, nb, c, ge) {
  q := 0
  for a in 0 .. c {
    d := lr(ys, xm, o, nb, a, c, ge + 2 + q + q)
    q := q + d
    d := 0
  }
  mem[ge] := c
  mem[ge + 1] := q
  return q
}

/-- The spec of `mlLeafG` on `x`: the area at `ge` has `x.L ≥ 2 |Y|² + 2` zeros, and gets
`(mlLeafGraph N Y R).encode` in front. The result is the number of edges. -/
def mlLeafGSpec (w : ℕ) : Spec MlLeafArg where
  pre := fun x args => ⨆ (ys : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (ge : ℕ),
    ⌜args = [ys, xm, o, nb, x.Y.length, ge] ∧ 2 * (x.Y.length * x.Y.length) + 2 ≤ x.L ∧
      MlLeafFacts x ∧ ge + x.L < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ys x.Y * Assn.list xm (wsMarks x.n x.R) * Assn.adj o nb x.n x.N *
      Assn.list ge (List.replicate x.L 0)
  post := fun x args r => ⨆ (ys : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (ge : ℕ),
    ⌜args = [ys, xm, o, nb, x.Y.length, ge] ∧ r = (mlLeafGraph x.N x.Y x.R).m⌝ *
      Assn.list ys x.Y * Assn.list xm (wsMarks x.n x.R) * Assn.adj o nb x.n x.N *
      Assn.list ge ((mlLeafGraph x.N x.Y x.R).encode ++
        List.replicate (x.L - (2 + 2 * (mlLeafGraph x.N x.Y x.R).m)) 0)

/-- The cost of `mlLeafG`, cubic in the size `c` of the leaf. -/
def mlLeafGCost (c : ℕ) : ℕ := c * (c * (30 * c + 150) + 70) + 60

theorem mlLeafG_meets {w : ℕ} {p : Program} {f lr : ℕ} (hp : p.procs[f]? = some (mlLeafG lr))
    (hlr : Meets w p lr ((mlLeafRowSpec w).withCost fun x _ =>
      x.1.Y.length * (30 * x.1.Y.length + 150) + 30)) :
    Meets w p f ((mlLeafGSpec w).withCost fun x _ => mlLeafGCost x.Y.length) := by
  sep_enter x with hL hF hge hw1
  unfold mlLeafGCost
  have h2 : List.replicate x.L 0 = [0, 0] ++ List.replicate (x.L - 2) 0 := by
    obtain ⟨L', hL'⟩ : ∃ L', x.L = 2 + L' := ⟨x.L - 2, by wr_omega⟩
    rw [hL', List.replicate_add, Nat.add_sub_cancel_left]; rfl
  sep_apply (show Assn.list ge (List.replicate x.L 0) = Assn.list ge [0, 0] *
      Assn.list (ge + 2) (edgeCells (mlEdgesTo x.N x.Y x.R x.Y.length 0) ++
        List.replicate (x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length 0).length) 0) by
    rw [h2, Assn.list_append]; simp [mlEdgesTo, edgeCells])
  sep_step
  sep_for fun a => ⟨[ys, xm, o, nb, x.Y.length, ge, (mlEdgesTo x.N x.Y x.R x.Y.length a).length,
      a, 0], a ≤ x.Y.length,
    (x.Y.length * (30 * x.Y.length + 150) + 60) * (x.Y.length - a) + 20,
    [Assn.list ys x.Y, Assn.list xm (wsMarks x.n x.R), Assn.adj o nb x.n x.N, Assn.list ge [0, 0],
      Assn.list (ge + 2) (edgeCells (mlEdgesTo x.N x.Y x.R x.Y.length a) ++
        List.replicate (x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length a).length) 0)]⟩
  · have hle := length_mlEdgesTo_le x.N x.Y x.R x.Y.length a
    have hrow := length_mlRowE_le x.N x.Y x.R a x.Y.length
    have hmul : (a + 1) * x.Y.length ≤ x.Y.length * x.Y.length :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have hexp : (a + 1) * x.Y.length = a * x.Y.length + x.Y.length := by ring
    have hc : (x.Y.length * (30 * x.Y.length + 150) + 60) * (x.Y.length - a) =
        (x.Y.length * (30 * x.Y.length + 150) + 60) * (x.Y.length - (a + 1)) +
          (x.Y.length * (30 * x.Y.length + 150) + 60) := by
      rw [show x.Y.length - a = x.Y.length - (a + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    have hcl : (edgeCells (mlEdgesTo x.N x.Y x.R x.Y.length a)).length =
        (mlEdgesTo x.N x.Y x.R x.Y.length a).length +
          (mlEdgesTo x.N x.Y x.R x.Y.length a).length := by
      rw [length_edgeCells]; wr_omega
    sep_apply (Assn.list_append (ge + 2) (edgeCells (mlEdgesTo x.N x.Y x.R x.Y.length a))
      (List.replicate (x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length a).length) 0))
    rw [hcl]
    sep_step from ((x, a, x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length a).length) :
      MlLeafArg × ℕ × ℕ)
    sep_apply (Assn.list_append (ge + 2) (edgeCells (mlEdgesTo x.N x.Y x.R x.Y.length a))
      (edgeCells (mlRowE x.N x.Y x.R a x.Y.length) ++
        List.replicate (x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length a).length -
          2 * (mlRowE x.N x.Y x.R a x.Y.length).length) 0)).symm
    sep_step
    sep_step
    all_goals first
      | (rw [mlEdgesTo_succ, edgeCells_append', List.append_assoc, List.length_append,
          show x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length a).length -
              2 * (mlRowE x.N x.Y x.R a x.Y.length).length =
            x.L - 2 - 2 * ((mlEdgesTo x.N x.Y x.R x.Y.length a).length +
              (mlRowE x.N x.Y x.R a x.Y.length).length) by wr_omega])
      | (rw [mlEdgesTo_succ, List.length_append]; wr_omega)
  · sep_step
    sep_step
    simp only [List.set_cons_zero, List.set_cons_succ]
    sep_apply (show Assn.list ge [x.Y.length, (mlEdgesTo x.N x.Y x.R x.Y.length x.Y.length).length] *
        Assn.list (ge + 2) (edgeCells (mlEdgesTo x.N x.Y x.R x.Y.length x.Y.length) ++
          List.replicate (x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length x.Y.length).length) 0) =
        Assn.list ge ((mlLeafGraph x.N x.Y x.R).encode ++
          List.replicate (x.L - (2 + 2 * (mlLeafGraph x.N x.Y x.R).m)) 0) by
      rw [show x.L - (2 + 2 * (mlLeafGraph x.N x.Y x.R).m) =
        x.L - 2 - 2 * (mlEdgesTo x.N x.Y x.R x.Y.length x.Y.length).length by
          simp only [mlLeafGraph, Graph.m]; wr_omega]
      exact (Assn.list_append ge [x.Y.length,
        (mlEdgesTo x.N x.Y x.R x.Y.length x.Y.length).length] _).symm)
    sep_step

end MinorDecomp
