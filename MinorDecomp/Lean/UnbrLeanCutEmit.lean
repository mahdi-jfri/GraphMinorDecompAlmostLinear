module

public import MinorDecomp.Lean.UnbrLeanCutNum
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the small graph of Korhonen's Lemma 15.18

After the numbering of `N[C]` (`UnbrLeanCutNum.lean`), the proof of Lemma 15.18
(`lem:alinkedwitness`) writes the graph `G[N[C]]` without the edges inside
`N(C)`. The programs of this file write it as `Graph.encode` of `alGraph N L |C|`: the number of
vertices, the number of edges, and then the ends of each edge.

* `alEmitNbr` scans the neighbour list of the vertex `L[i]` of `C` and writes the edge
  `(i, idx(y))` for each neighbour `y` with `i < idx(y)` (`alEdgesAt`).
* `alEmit` does this for all `i < |C|` and then writes the two counts.

Each edge of the small graph with both ends in `C` is written once, from its smaller end, and each
edge between `C` and `N(C)` is written once, from its end in `C`. The work is
`O(|C| + ∑_{c ∈ C} deg(c))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Lists of edge cells -/

lemma alSet_zero (X : List ℕ) (k a : ℕ) :
    (X ++ List.replicate (k + 1) 0).set X.length a = (X ++ [a]) ++ List.replicate k 0 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ, List.set_cons_zero,
    List.append_assoc, List.singleton_append]

lemma length_edgeCells (E : List (ℕ × ℕ)) : (edgeCells E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [edgeCells, List.flatMap_cons, List.length_append] at ih ⊢; simp; wr_omega

lemma edgeCells_concat (E : List (ℕ × ℕ)) (a b : ℕ) :
    edgeCells (E ++ [(a, b)]) = edgeCells E ++ [a, b] := by
  simp [edgeCells, List.flatMap_append]

/-- Writing one edge into the buffer of edge cells. -/
lemma alSet_edge (E : List (ℕ × ℕ)) {M : ℕ} (h : E.length < M) (a b : ℕ) :
    ((edgeCells E ++ List.replicate (2 * (M - E.length)) 0).set (2 * E.length) a).set
      (2 * E.length + 1) b =
      edgeCells (E ++ [(a, b)]) ++ List.replicate (2 * (M - (E ++ [(a, b)]).length)) 0 := by
  have e1 : 2 * (M - E.length) = (2 * (M - (E.length + 1)) + 1) + 1 := by wr_omega
  rw [e1, ← length_edgeCells, alSet_zero, show (edgeCells E).length + 1 =
    (edgeCells E ++ [a]).length by simp, alSet_zero, edgeCells_concat, List.length_append,
    List.length_singleton]
  simp

/-! ## The edges from one vertex -/

/-- Write the edges `(i, idx(y))` for the neighbours `y` of `c` with `i < idx(y)`, after the
`m` edges already in the buffer at `g`. Returns the new number of edges. -/
wram_def alEmitNbr (o, nb, nm, g, i, c, m) {
  lo := mem[o + c]
  hi := mem[o + c + 1]
  for j in lo .. hi {
    if i + 1 < mem[nm + mem[nb + j]] {
      mem[g + m + m] := i
      mem[g + m + m + 1] := mem[nm + mem[nb + j]] - 1
      m := m + 1
    }
  }
  return m
}

/-- `alEmitNbr` appends `alEdgesAt L i (N c)` to the list `E` of edges in the buffer. -/
def alEmitNbrSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (n, N, L, E, M, i, c) args => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (g : ℕ),
    ⌜args = [o, nb, nm, g, i, c, E.length] ∧ c < n ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧
      (∀ y ∈ N c, y ∈ L) ∧ (E ++ alEdgesAt L i (N c)).length ≤ M ∧ i + 1 < 2 ^ w ∧
      M < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n L 0) *
      Assn.list g (edgeCells E ++ List.replicate (2 * (M - E.length)) 0)
  post := fun (n, N, L, E, M, i, c) args r => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (g : ℕ),
    ⌜args = [o, nb, nm, g, i, c, E.length] ∧ r = (E ++ alEdgesAt L i (N c)).length⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n L 0) *
      Assn.list g (edgeCells (E ++ alEdgesAt L i (N c)) ++
        List.replicate (2 * (M - (E ++ alEdgesAt L i (N c)).length)) 0)

theorem alEmitNbr_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some alEmitNbr) :
    Meets w p f ((alEmitNbrSpec w).withCost fun x _ =>
      60 * (x.2.1 x.2.2.2.2.2.2).length + 30) := by
  sep_enter ⟨n, N, L, E, M, i, c⟩ with hc hNn hNL hfit hw hMw
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[c]'(by wr_omega) = start N c := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have e0 : E ++ alEdgesAt L i ((N c).take (start N c - start N c)) = E := by
    simp [alEdgesAt]
  sep_apply (show Assn.list g (edgeCells E ++ List.replicate (2 * (M - E.length)) 0) =
    Assn.list g (edgeCells (E ++ alEdgesAt L i ((N c).take (start N c - start N c))) ++
      List.replicate (2 * (M - (E ++ alEdgesAt L i ((N c).take (start N c - start N c))).length))
        0) by rw [e0])
  sep_for fun j => ⟨[o, nb, nm, g, i, c,
      (E ++ alEdgesAt L i ((N c).take (j - start N c))).length,
      start N c, start N c + (N c).length, j], start N c ≤ j,
    45 * (start N c + (N c).length - j) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N), Assn.list nm (alIdx n L 0),
      Assn.list g (edgeCells (E ++ alEdgesAt L i ((N c).take (j - start N c))) ++
        List.replicate (2 * (M - (E ++ alEdgesAt L i ((N c).take (j - start N c))).length)) 0)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N c + r := ⟨j - start N c, by wr_omega⟩
    have hr : r < (N c).length := by wr_omega
    rw [Nat.add_sub_cancel_left, show start N c + r + 1 - start N c = r + 1 by wr_omega]
    have hlt := length_targets n N
    have hsu := start_succ N c
    have hsn := start_mono N (show c + 1 ≤ n by wr_omega)
    have hT : (targets n N)[start N c + r]'(by wr_omega) = (N c)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hc hr, List.getD_eq_getElem _ _ hr]
    have hx : (N c)[r] < n := hNn c hc _ (List.getElem_mem hr)
    have hyL : (N c)[r] ∈ L := hNL _ (List.getElem_mem hr)
    have htk : (N c).take (r + 1) = (N c).take r ++ [(N c)[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some]
    have hnm : (alIdx n L 0)[(N c)[r]]'(by simp; exact hx) = L.idxOf (N c)[r] + 1 := by
      rw [getElem_alIdx, List.drop_zero]; simp [hyL]
    have hx' : (targets n N)[start N c + r] < (alIdx n L 0).length := by
      rw [hT, length_alIdx]; exact hx
    rw [htk, alEdgesAt_concat, ← List.append_assoc]
    generalize hF : E ++ alEdgesAt L i ((N c).take r) = F
    have hpre : (F ++ if i < L.idxOf (N c)[r] then [(i, L.idxOf (N c)[r])] else []).length ≤
        (E ++ alEdgesAt L i (N c)).length := by
      rw [← hF, List.append_assoc, ← alEdgesAt_concat, ← htk, List.length_append,
        List.length_append]
      have : (alEdgesAt L i ((N c).take (r + 1))).length ≤ (alEdgesAt L i (N c)).length := by
        unfold alEdgesAt
        rw [List.length_map, List.length_map]
        exact ((List.take_sublist _ _).filter _).length_le
      wr_omega
    sep_step
    · simp only [hT, getElem_alIdx, List.drop_zero, hyL, ↓reduceIte] at hcond
      have hlt' : i < L.idxOf (N c)[r] := by wr_omega
      simp only [hlt', ↓reduceIte] at hpre ⊢
      have hFM : F.length < M := by
        rw [List.length_append, List.length_singleton] at hpre; wr_omega
      have hl1 : F.length + F.length < (edgeCells F ++ List.replicate (2 * (M - F.length)) 0).length := by
        simp only [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
      have hl2 : F.length + F.length + 1 <
          (edgeCells F ++ List.replicate (2 * (M - F.length)) 0).length := by
        simp only [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
      sep_step
      rw [show F.length + F.length = 2 * F.length by wr_omega]
      sep_step
      simp only [hT, getElem_alIdx, List.drop_zero, hyL, ↓reduceIte, Nat.add_sub_cancel]
      rw [show F.length + F.length + 1 = 2 * F.length + 1 by wr_omega, alSet_edge F hFM]
      sep_step
    · simp only [hT, getElem_alIdx, List.drop_zero, hyL, ↓reduceIte] at hcond
      have hlt' : ¬ i < L.idxOf (N c)[r] := by wr_omega
      simp only [hlt', ↓reduceIte, List.append_nil]
      sep_run
  · rw [show start N c + (N c).length - start N c = (N c).length by wr_omega, List.take_length]
    sep_apply (adj_eq o nb n N)
    sep_run
  all_goals rw [e0]

/-! ## All edges -/

lemma length_alEdges_mono (N : ℕ → List ℕ) (L : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (alEdges N L i).length ≤ (alEdges N L j).length := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by wr_omega⟩
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← add_assoc, alEdges_succ, List.length_append]
    have := ih (by wr_omega)
    wr_omega

/-- Write `Graph.encode` of the small graph into the buffer at `g`: the edges from each number
`i < r` (with `L[i]` at `vl + i`), then the number `nn` of vertices and the number of edges.
Returns the number of edges. -/
wram_def alEmit (emitNbr : ℕ) (o, nb, nm, vl, g, r, nn) {
  m := 0
  for i in 0 .. r {
    m := emitNbr(o, nb, nm, g + 2, i, mem[vl + i], m)
  }
  mem[g] := nn
  mem[g + 1] := m
  return m
}

/-- `alEmit` on the numbering list `L` (listed at `vl`, followed by `vr`) and a zero buffer of
`2 M + 2` cells: it writes `(alGraph N L r).encode` followed by zeros. -/
def alEmitSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, N, L, vr, M, r) args => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (vl : ℕ) (g : ℕ),
    ⌜args = [o, nb, nm, vl, g, r, L.length] ∧ r ≤ L.length ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧
      (∀ i < r, L.getD i 0 < n ∧ ∀ y ∈ N (L.getD i 0), y ∈ L) ∧
      (alEdges N L r).length ≤ M ∧ L.length < 2 ^ w ∧ 2 < 2 ^ w ∧ g + 2 * M + 2 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n L 0) * Assn.list vl (L ++ vr) *
      Assn.list g (List.replicate (2 * M + 2) 0)
  post := fun (n, N, L, vr, M, r) args v => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (vl : ℕ) (g : ℕ),
    ⌜args = [o, nb, nm, vl, g, r, L.length] ∧ v = (alEdges N L r).length⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n L 0) * Assn.list vl (L ++ vr) *
      Assn.list g ((alGraph N L r).encode ++
        List.replicate (2 * (M - (alEdges N L r).length)) 0)

/-- The cost of `alEmit`. -/
def alEmitCost (N : ℕ → List ℕ) (L : List ℕ) (r : ℕ) : ℕ :=
  60 * alDeg N (L.take r) + 60 * r + 40

theorem alEmit_meets {w : ℕ} {p : Program} {f emitNbr : ℕ} (hp : p.procs[f]? = some (alEmit emitNbr))
    (hnbr : Meets w p emitNbr ((alEmitNbrSpec w).withCost fun x _ =>
      60 * (x.2.1 x.2.2.2.2.2.2).length + 30)) :
    Meets w p f ((alEmitSpec w).withCost fun x _ => alEmitCost x.2.1 x.2.2.1 x.2.2.2.2.2) := by
  sep_enter ⟨n, N, L, vr, M, r⟩ with hrL hNn hC hfit hw hw2 hgw
  have e2 : List.replicate (2 * M + 2) 0 = 0 :: 0 :: List.replicate (2 * M) 0 := by
    rw [show 2 * M + 2 = 2 * M + 1 + 1 by wr_omega, List.replicate_succ, List.replicate_succ]
  sep_apply (show Assn.list g (List.replicate (2 * M + 2) 0) =
    (g ↦ 0) * (g + 1 ↦ 0) * Assn.list (g + 1 + 1) (edgeCells (alEdges N L 0) ++
      List.replicate (2 * (M - (alEdges N L 0).length)) 0) by
    rw [e2, Assn.list_cons, Assn.list_cons, mul_assoc]; simp [alEdges_zero, edgeCells])
  sep_step
  have hpre : ∀ i ≤ r, (alEdges N L i).length ≤ M := fun i hi =>
    le_trans (length_alEdges_mono N L hi) hfit
  sep_for fun i => ⟨[o, nb, nm, vl, g, r, L.length, (alEdges N L i).length, i], i ≤ r,
    60 * alDeg N ((L.take r).drop i) + 50 * (r - i) + 20,
    [Assn.adj o nb n N, Assn.list nm (alIdx n L 0), Assn.list vl (L ++ vr), (g ↦ 0),
      (g + 1 ↦ 0), Assn.list (g + 1 + 1) (edgeCells (alEdges N L i) ++
        List.replicate (2 * (M - (alEdges N L i).length)) 0)]⟩
  · have hi : i < r := hhi
    have hiL : i < L.length := by wr_omega
    have hget : (L ++ vr)[i]'(by simp; wr_omega) = L.getD i 0 := by
      rw [List.getElem_append_left hiL, List.getD_eq_getElem _ _ hiL]
    have htr : i < (L.take r).length := by simp; wr_omega
    have hdeg := alDeg_drop (N := N) htr
    have hLi : (L.take r)[i] = L.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ hiL]
    rw [hLi] at hdeg
    have hfit' : (alEdges N L i ++ alEdgesAt L i (N (L.getD i 0))).length ≤ M := by
      rw [← alEdges_succ]; exact hpre (i + 1) hi
    rw [alEdges_succ]
    have hCi1 := (hC i hi).1
    have hCi2 := (hC i hi).2
    sep_step from (n, N, L, alEdges N L i, M, i, L.getD i 0)
  · sep_step
    sep_step
    sep_run
    rw [show (alGraph N L r).encode = L.length :: (alEdges N L r).length ::
      edgeCells (alEdges N L r) from rfl, List.cons_append, List.cons_append, Assn.list_cons,
      Assn.list_cons]
    sep_entail
  all_goals (simp only [alEmitCost, List.drop_zero]; try wr_omega)

end MinorDecomp
