module

public import MinorDecomp.Flow.WeightedCutMath
public import MinorDecomp.Lean.UnbrLeanCutEmit
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the blow-up of a vertex-weighted graph

The weighted minimum cut of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) runs
`disjointPaths` on the blow-up `wcGraph G w` of `WeightedCutMath.lean`. The programs of this file
write the edges of the blow-up, `edgeCells (wcEdges G w)`, from the encoding `G.encode`, the weights
and the offsets `wcOff w v` of the copies.

* `wcRow` writes the edges from one copy `a` of `u` to the `b` copies `ob, …, ob + b - 1` of `v`.
* `wcEdgeRows` does this for the `w(u)` copies of `u`.
* `wcEmit` does this for each edge `(u, v)` of `G`.

The work is `O(m + |wcEdges G w|)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## One row -/

/-- The edges from `a` to `ob, …, ob + b - 1`. -/
def wcRowE (a ob b : ℕ) : List (ℕ × ℕ) := (List.range b).map fun j => (a, ob + j)

@[simp] lemma length_wcRowE (a ob b : ℕ) : (wcRowE a ob b).length = b := by simp [wcRowE]

lemma wcRowE_succ (a ob b : ℕ) : wcRowE a ob (b + 1) = wcRowE a ob b ++ [(a, ob + b)] := by
  simp [wcRowE, List.range_succ]

/-- Write the edges from `a` to `ob, …, ob + b - 1` after the `q` edges in the buffer at `g`. -/
wram_def wcRow (g, a, ob, b, q) {
  for j in 0 .. b {
    mem[g + q + q] := a
    mem[g + q + q + 1] := ob + j
    q := q + 1
  }
  return q
}

/-- `wcRow` appends `wcRowE a ob b` to the list `E` of edges in the buffer. -/
def wcRowSpec (w : ℕ) : Spec (List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (E, M, a, ob, b) args => ⨆ (g : ℕ),
    ⌜args = [g, a, ob, b, E.length] ∧ E.length + b ≤ M ∧ M < 2 ^ w ∧ ob + b < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list g (edgeCells E ++ List.replicate (2 * (M - E.length)) 0)
  post := fun (E, M, a, ob, b) args r => ⨆ (g : ℕ),
    ⌜args = [g, a, ob, b, E.length] ∧ r = E.length + b⌝ *
    Assn.list g (edgeCells (E ++ wcRowE a ob b) ++
      List.replicate (2 * (M - (E ++ wcRowE a ob b).length)) 0)

theorem wcRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wcRow) :
    Meets w p f ((wcRowSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 20) := by
  sep_enter ⟨E, M, a, ob, b⟩ with hfit hMw hobw hw
  have e0 : E ++ wcRowE a ob 0 = E := by simp [wcRowE]
  sep_apply (show Assn.list g (edgeCells E ++ List.replicate (2 * (M - E.length)) 0) =
    Assn.list g (edgeCells (E ++ wcRowE a ob 0) ++
      List.replicate (2 * (M - (E ++ wcRowE a ob 0).length)) 0) by rw [e0])
  sep_for fun j => ⟨[g, a, ob, b, E.length + j, j], j ≤ b, 25 * (b - j) + 5,
    [Assn.list g (edgeCells (E ++ wcRowE a ob j) ++
      List.replicate (2 * (M - (E ++ wcRowE a ob j).length)) 0)]⟩
  · generalize hF : E ++ wcRowE a ob j = F
    have hFl : F.length = E.length + j := by rw [← hF]; simp
    have hFM : F.length < M := by wr_omega
    have hl1 : F.length + F.length <
        (edgeCells F ++ List.replicate (2 * (M - F.length)) 0).length := by
      simp only [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
    have hl2 : F.length + F.length + 1 <
        (edgeCells F ++ List.replicate (2 * (M - F.length)) 0).length := by
      simp only [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
    rw [← hFl]
    sep_step
    rw [show F.length + F.length = 2 * F.length by wr_omega]
    sep_step
    rw [show F.length + F.length + 1 = 2 * F.length + 1 by wr_omega, alSet_edge F hFM,
      show E ++ wcRowE a ob (j + 1) = F ++ [(a, ob + j)] by rw [wcRowE_succ, ← hF,
        List.append_assoc]]
    sep_run
  · sep_run

/-! ## The rows of one edge -/

/-- The edges from the copies `oa, …, oa + a - 1` to the copies `ob, …, ob + b - 1`. -/
def wcRowsE (oa a ob b : ℕ) : List (ℕ × ℕ) := (List.range a).flatMap fun i => wcRowE (oa + i) ob b

@[simp] lemma length_wcRowsE (oa a ob b : ℕ) : (wcRowsE oa a ob b).length = a * b := by
  induction a with
  | zero => simp [wcRowsE]
  | succ a ih =>
    simp only [wcRowsE, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp [ih, Nat.succ_mul]

lemma wcRowsE_succ (oa a ob b : ℕ) :
    wcRowsE oa (a + 1) ob b = wcRowsE oa a ob b ++ wcRowE (oa + a) ob b := by
  simp [wcRowsE, List.range_succ, List.flatMap_append]

/-- Write the edges from the copies `oa, …, oa + a - 1` to the copies `ob, …, ob + b - 1`. -/
wram_def wcEdgeRows (row : ℕ) (g, oa, a, ob, b, q) {
  for i in 0 .. a {
    q := row(g, oa + i, ob, b, q)
  }
  return q
}

/-- `wcEdgeRows` appends `wcRowsE oa a ob b` to the list `E` of edges in the buffer. -/
def wcEdgeRowsSpec (w : ℕ) : Spec (List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (E, M, oa, a, ob, b) args => ⨆ (g : ℕ),
    ⌜args = [g, oa, a, ob, b, E.length] ∧ E.length + a * b ≤ M ∧ M < 2 ^ w ∧ ob + b < 2 ^ w ∧
      oa + a < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list g (edgeCells E ++ List.replicate (2 * (M - E.length)) 0)
  post := fun (E, M, oa, a, ob, b) args r => ⨆ (g : ℕ),
    ⌜args = [g, oa, a, ob, b, E.length] ∧ r = E.length + a * b⌝ *
    Assn.list g (edgeCells (E ++ wcRowsE oa a ob b) ++
      List.replicate (2 * (M - (E ++ wcRowsE oa a ob b).length)) 0)

/-- The cost of `wcEdgeRows`. -/
def wcEdgeRowsCost (a b : ℕ) : ℕ := (40 * b + 60) * a + 20

theorem wcEdgeRows_meets {w : ℕ} {p : Program} {f row : ℕ}
    (hp : p.procs[f]? = some (wcEdgeRows row))
    (hrow : Meets w p row ((wcRowSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 20)) :
    Meets w p f ((wcEdgeRowsSpec w).withCost fun x _ => wcEdgeRowsCost x.2.2.2.1 x.2.2.2.2.2) := by
  sep_enter ⟨E, M, oa, a, ob, b⟩ with hfit hMw hobw hoaw hw
  have e0 : E ++ wcRowsE oa 0 ob b = E := by simp [wcRowsE]
  sep_apply (show Assn.list g (edgeCells E ++ List.replicate (2 * (M - E.length)) 0) =
    Assn.list g (edgeCells (E ++ wcRowsE oa 0 ob b) ++
      List.replicate (2 * (M - (E ++ wcRowsE oa 0 ob b).length)) 0) by rw [e0])
  sep_for fun i => ⟨[g, oa, a, ob, b, E.length + i * b, i], i ≤ a,
    (40 * b + 45) * (a - i) + 5,
    [Assn.list g (edgeCells (E ++ wcRowsE oa i ob b) ++
      List.replicate (2 * (M - (E ++ wcRowsE oa i ob b).length)) 0)]⟩
  · have hib : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ (by wr_omega)
    have hlen : (E ++ wcRowsE oa i ob b).length = E.length + i * b := by simp
    have hpre1 : (E ++ wcRowsE oa i ob b).length + b ≤ M := by
      have := add_one_mul i b
      rw [hlen]; wr_omega
    have hoi : oa + i < 2 ^ w := by wr_omega
    rw [← hlen]
    sep_step from (E ++ wcRowsE oa i ob b, M, oa + i, ob, b)
    rw [List.append_assoc, ← wcRowsE_succ]
  · sep_run
  all_goals first
    | wr_omega
    | (simp only [wcEdgeRowsCost, Nat.sub_zero]; push_cast; wr_nlinarith)

/-! ## All the edges -/

/-- The weights as a function: `w(v) = wl[v]`. -/
def wcW (wl : List ℕ) (v : ℕ) : ℕ := wl.getD v 0

/-- The array of the offsets of the copies: `wcOff w v` for `v ≤ n`. -/
def wcOffs (wl : List ℕ) (n : ℕ) : List ℕ := (List.range (n + 1)).map (wcOff (wcW wl))

@[simp] lemma length_wcOffs (wl : List ℕ) (n : ℕ) : (wcOffs wl n).length = n + 1 := by
  simp [wcOffs]

lemma getElem_wcOffs (wl : List ℕ) (n : ℕ) {v : ℕ} (hv : v < (wcOffs wl n).length) :
    (wcOffs wl n)[v] = wcOff (wcW wl) v := by
  simp [wcOffs]

/-- The rows of the edge `e`. -/
def wcEdgeE (wl : List ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  wcRowsE (wcOff (wcW wl) e.1) (wcW wl e.1) (wcOff (wcW wl) e.2) (wcW wl e.2)

lemma wcEdges_eq (G : Graph) (wl : List ℕ) : wcEdges G (wcW wl) = G.edges.flatMap (wcEdgeE wl) :=
  rfl

/-- The cost of the edge `e` in `wcEmit`. -/
def wcEdgeCost (wl : List ℕ) (e : ℕ × ℕ) : ℕ := wcEdgeRowsCost (wcW wl e.1) (wcW wl e.2) + 60

/-- Write the edges of the blow-up into the buffer at `g`. Returns their number. -/
wram_def wcEmit (rows : ℕ) (ge, wa, op, g) {
  m := mem[ge + 1]
  q := 0
  for e in 0 .. m {
    q := rows(g, mem[op + mem[ge + e + e + 2]], mem[wa + mem[ge + e + e + 2]],
      mem[op + mem[ge + e + e + 3]], mem[wa + mem[ge + e + e + 3]], q)
  }
  return q
}

/-- `wcEmit` writes `edgeCells (wcEdges G w)` for the weights `w = wcW wl`. -/
def wcEmitSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, wl, M) args => ⨆ (ge : ℕ) (wa : ℕ) (op : ℕ) (g : ℕ),
    ⌜args = [ge, wa, op, g] ∧ G.IsValid ∧ wl.length = G.n ∧
      (wcEdges G (wcW wl)).length ≤ M ∧ M < 2 ^ w ∧ wcOff (wcW wl) G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ge G.encode * Assn.list wa wl * Assn.list op (wcOffs wl G.n) *
      Assn.list g (List.replicate (2 * M) 0)
  post := fun (G, wl, M) args r => ⨆ (ge : ℕ) (wa : ℕ) (op : ℕ) (g : ℕ),
    ⌜args = [ge, wa, op, g] ∧ r = (wcEdges G (wcW wl)).length⌝ *
    Assn.list ge G.encode * Assn.list wa wl * Assn.list op (wcOffs wl G.n) *
      Assn.list g (edgeCells (wcEdges G (wcW wl)) ++
        List.replicate (2 * (M - (wcEdges G (wcW wl)).length)) 0)

/-- The cost of `wcEmit`. -/
def wcEmitCost (G : Graph) (wl : List ℕ) : ℕ := (G.edges.map (wcEdgeCost wl)).sum + 30

lemma wc_sum_sub (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (hf : ∀ x, 10 ≤ f x) :
    (L.map fun x => f x - 10).sum + 10 * L.length = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := hf a
    wr_omega

lemma wc_encode_eq (G : Graph) : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
  simp [Graph.encode, encPairs, edgeCells, Graph.m]

theorem wcEmit_meets {w : ℕ} {p : Program} {f rows : ℕ} (hp : p.procs[f]? = some (wcEmit rows))
    (hrows : Meets w p rows ((wcEdgeRowsSpec w).withCost fun x _ =>
      wcEdgeRowsCost x.2.2.2.1 x.2.2.2.2.2)) :
    Meets w p f ((wcEmitSpec w).withCost fun x _ => wcEmitCost x.1 x.2.1) := by
  sep_enter ⟨G, wl, M⟩ with hG hwl hM hMw hOw hw
  wr_set W := wcW wl with hW
  have henc := wc_encode_eq G
  have hlenc : G.encode.length = 2 + (G.m + G.m) := by
    rw [henc]; simp [length_edgeCells, Graph.m]; wr_omega
  have hm1 : G.encode[1]'(by wr_omega) = G.m := by simp [henc]
  have hlo := length_wcOffs wl G.n
  sep_step
  rw [hm1] at hm
  subst hm
  sep_step
  have e0 : (G.edges.take 0).flatMap (wcEdgeE wl) = [] := by simp
  sep_apply (show Assn.list g (List.replicate (2 * M) 0) =
    Assn.list g (edgeCells ((G.edges.take 0).flatMap (wcEdgeE wl)) ++
      List.replicate (2 * (M - ((G.edges.take 0).flatMap (wcEdgeE wl)).length)) 0) by
    rw [e0]; simp [edgeCells])
  sep_for fun e => ⟨[ge, wa, op, g, G.m, ((G.edges.take e).flatMap (wcEdgeE wl)).length, e],
    e ≤ G.m, ((G.edges.drop e).map fun x => wcEdgeCost wl x - 10).sum + 5,
    [Assn.list ge G.encode, Assn.list wa wl, Assn.list op (wcOffs wl G.n),
      Assn.list g (edgeCells ((G.edges.take e).flatMap (wcEdgeE wl)) ++
        List.replicate (2 * (M - ((G.edges.take e).flatMap (wcEdgeE wl)).length)) 0)]⟩
  · have he : e < G.edges.length := hhi
    have hgd : G.edges.getD e (0, 0) = G.edges[e] := List.getD_eq_getElem _ _ he
    obtain ⟨hu, hv⟩ := hG _ (List.getElem_mem he)
    have hel : e + e < (edgeCells G.edges).length := by rw [length_edgeCells]; wr_omega
    have hel' : e + e + 1 < (edgeCells G.edges).length := by rw [length_edgeCells]; wr_omega
    have hx1 : G.encode[e + e + 2]'(by wr_omega) = G.edges[e].1 := by
      simp only [henc]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
      rw [WordRAM.Std.edgeCells_getElem_fst he hel, hgd]
    have hx2 : G.encode[e + e + 3]'(by wr_omega) = G.edges[e].2 := by
      simp only [henc]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, show e + e + 3 - 2 = e + e + 1 by wr_omega]
      rw [WordRAM.Std.edgeCells_getElem_snd he hel', hgd]
    have hw1 : wl[G.edges[e].1]'(by wr_omega) = W G.edges[e].1 := by
      rw [hW, wcW, List.getD_eq_getElem _ _ (by wr_omega)]
    have hw2 : wl[G.edges[e].2]'(by wr_omega) = W G.edges[e].2 := by
      rw [hW, wcW, List.getD_eq_getElem _ _ (by wr_omega)]
    have ho1 : (wcOffs wl G.n)[G.edges[e].1]'(by wr_omega) = wcOff W G.edges[e].1 :=
      getElem_wcOffs wl G.n _
    have ho2 : (wcOffs wl G.n)[G.edges[e].2]'(by wr_omega) = wcOff W G.edges[e].2 :=
      getElem_wcOffs wl G.n _
    have htk : G.edges.take (e + 1) = G.edges.take e ++ [G.edges[e]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem he, Option.toList_some]
    have hEe : (G.edges.take (e + 1)).flatMap (wcEdgeE wl) =
        (G.edges.take e).flatMap (wcEdgeE wl) ++ wcEdgeE wl G.edges[e] := by
      rw [htk, List.flatMap_append, List.flatMap_singleton]
    have hle : ((G.edges.take (e + 1)).flatMap (wcEdgeE wl)).length ≤ M := by
      have hsplit : wcEdges G W = (G.edges.take (e + 1)).flatMap (wcEdgeE wl) ++
          (G.edges.drop (e + 1)).flatMap (wcEdgeE wl) := by
        rw [hW, wcEdges_eq, ← List.flatMap_append, List.take_append_drop]
      have := congrArg List.length hsplit
      rw [List.length_append] at this
      wr_omega
    have hpre : ((G.edges.take e).flatMap (wcEdgeE wl)).length +
        W G.edges[e].1 * W G.edges[e].2 ≤ M := by
      rw [hEe, List.length_append] at hle
      simpa [wcEdgeE, hW] using hle
    have hob1 : wcOff W G.edges[e].1 + W G.edges[e].1 < 2 ^ w := by
      have := wcOff_mono W (show G.edges[e].1 + 1 ≤ G.n by wr_omega)
      rw [wcOff_succ] at this; wr_omega
    have hob2 : wcOff W G.edges[e].2 + W G.edges[e].2 < 2 ^ w := by
      have := wcOff_mono W (show G.edges[e].2 + 1 ≤ G.n by wr_omega)
      rw [wcOff_succ] at this; wr_omega
    have hdrop : G.edges.drop e = G.edges[e] :: G.edges.drop (e + 1) :=
      List.drop_eq_getElem_cons he
    sep_step from ((G.edges.take e).flatMap (wcEdgeE wl), M, wcOff W G.edges[e].1,
      W G.edges[e].1, wcOff W G.edges[e].2, W G.edges[e].2)
    all_goals first
      | (simp only [hx1, ho1]; done)
      | (simp only [hx2, ho2]; done)
      | (simp only [hx1, hw1])
      | (simp only [hx2, hw2])
      | (rw [h_4, hEe, List.length_append]; simp [wcEdgeE, hW])
      | (rw [hdrop, List.map_cons, List.sum_cons]; unfold wcEdgeCost; simp only [← hW]; wr_omega)
      | (rw [show wcRowsE (wcOff W G.edges[e].1) (W G.edges[e].1) (wcOff W G.edges[e].2)
          (W G.edges[e].2) = wcEdgeE wl G.edges[e] from rfl, ← hEe])
  · have hall : G.edges.take G.m = G.edges := List.take_of_length_le (le_refl _)
    have hnil : G.edges.drop G.m = [] := List.drop_of_length_le (le_refl _)
    rw [hall, hnil, ← wcEdges_eq, ← hW]
    sep_run
  · have := wc_sum_sub G.edges (wcEdgeCost wl) (fun x => by unfold wcEdgeCost; wr_omega)
    have hGm : G.m = G.edges.length := rfl
    have h2 : ((G.edges.map fun x => wcEdgeCost wl x - 10).sum : ℤ) + 10 * G.m =
        ((G.edges.map (wcEdgeCost wl)).sum : ℤ) := by rw [hGm]; exact_mod_cast this
    simp only [wcEmitCost, List.drop_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    wr_omega

end MinorDecomp.Flow
