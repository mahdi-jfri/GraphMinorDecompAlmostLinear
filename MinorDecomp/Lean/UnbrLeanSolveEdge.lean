module

public import MinorDecomp.Lean.UnbrLeanSolveBag
import MinorDecomp.Wram.FastArithHook

/-!
# Writing out the tree edges of Lemma 15.13

`mlEdgeRow` reads the row `a` of the table of tree distances `slDM` and writes the pairs
`(o + a, o + b)` with `a < b` at distance `1`, in increasing order of `b`. `mlEdgesOut` does this
for every row. These are the tree edges of `TreeDecomp.sorted`, moved by `o`, as Main Lemma 4.9
needs them in the merged decomposition. The cost is `O(|V(T)|²)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The cells of a list of pairs, each pair moved by `o`. -/
def mlEdgeCells (o : ℕ) (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [o + e.1, o + e.2]

@[simp] lemma length_mlEdgeCells (o : ℕ) (es : List (ℕ × ℕ)) :
    (mlEdgeCells o es).length = 2 * es.length := by
  induction es with
  | nil => simp [mlEdgeCells]
  | cons e es ih =>
    simp only [mlEdgeCells, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

lemma mlEdgeCells_append (o : ℕ) (es fs : List (ℕ × ℕ)) :
    mlEdgeCells o (es ++ fs) = mlEdgeCells o es ++ mlEdgeCells o fs := by
  simp [mlEdgeCells, List.flatMap_append]

/-- The pairs `(a, b)` of row `a` with `b` below `c`. -/
noncomputable def mlRowPre (D : TreeDecomp) (a c : ℕ) : List (ℕ × ℕ) :=
  (((List.range c).filter fun b => a < b ∧ D.tdist a b = 1).map fun b => (a, b))

lemma mlRowPre_succ (D : TreeDecomp) (a c : ℕ) :
    mlRowPre D a (c + 1) = mlRowPre D a c ++ (if a < c ∧ D.tdist a c = 1 then [(a, c)] else []) := by
  unfold mlRowPre
  rw [List.range_succ, List.filter_append]
  split_ifs with h <;> simp [h]

lemma length_mlRowPre_le (D : TreeDecomp) (a c : ℕ) : (mlRowPre D a c).length ≤ c := by
  unfold mlRowPre; simpa using List.length_filter_le _ (List.range c)

/-- Write the tree edges `(o + a, o + b)` with `a < b` of row `a`. -/
wram_def mlEdgeRow (dm, K, a, o, oe) {
  q := 0
  for b in 0 .. K {
    if a < b {
      if mem[dm + a * K + b] == 1 {
        mem[oe + q + q] := o + a
        mem[oe + q + q + 1] := o + b
        q := q + 1
      }
    }
  }
  return q
}

/-- The spec of `mlEdgeRow` on `(D, a, o, L)`: the area at `oe` has `L ≥ 2 |V(T)|` zeros, and gets
the cells of the edges of row `a` in front. The result is their number. -/
def mlEdgeRowSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × ℕ) where
  pre := fun (D, a, o, L) args => ⨆ (dm : ℕ) (oe : ℕ),
    ⌜args = [dm, D.k, a, o, oe] ∧ a < D.k ∧ 2 * D.k ≤ L ∧ D.k * D.k < 2 ^ w ∧
      o + D.k < 2 ^ w ∧ oe + L < 2 ^ w⌝ *
      Assn.list dm D.slDM * Assn.list oe (List.replicate L 0)
  post := fun (D, a, o, L) args r => ⨆ (dm : ℕ) (oe : ℕ),
    ⌜args = [dm, D.k, a, o, oe] ∧ r = (D.sortedRow a).length⌝ *
      Assn.list dm D.slDM *
      Assn.list oe (mlEdgeCells o (D.sortedRow a) ++
        List.replicate (L - 2 * (D.sortedRow a).length) 0)

lemma set_two_zeros (pm : List ℕ) (x y r : ℕ) (hr : 2 ≤ r) :
    ((pm ++ List.replicate r 0).set pm.length x).set (pm.length + 1) y =
      (pm ++ [x, y]) ++ List.replicate (r - 2) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by wr_omega⟩
  rw [set_append_zeros _ _ _ (by wr_omega), show pm.length + 1 = (pm ++ [x]).length by simp,
    set_append_zeros _ _ _ (by wr_omega)]
  simp

theorem mlEdgeRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlEdgeRow) :
    Meets w p f ((mlEdgeRowSpec w).withCost fun x _ => 70 * x.1.k + 30) := by
  sep_enter ⟨D, a, o, L⟩ with ha hL hw ho hwo
  have hw1 : 1 < 2 ^ w := by
    have : 1 ≤ D.k * D.k := Nat.mul_pos (by wr_omega) (by wr_omega)
    wr_omega
  sep_apply (show Assn.list oe (List.replicate L 0) =
    Assn.list oe (mlEdgeCells o (mlRowPre D a 0) ++
      List.replicate (L - 2 * (mlRowPre D a 0).length) 0) by simp [mlRowPre, mlEdgeCells])
  sep_step
  sep_for fun b => ⟨[dm, D.k, a, o, oe, (mlRowPre D a b).length, b], b ≤ D.k,
    60 * (D.k - b) + 10,
    [Assn.list dm D.slDM,
      Assn.list oe (mlEdgeCells o (mlRowPre D a b) ++
        List.replicate (L - 2 * (mlRowPre D a b).length) 0)]⟩
  · have hle := length_mlRowPre_le D a b
    have hc : 60 * (D.k - b) = 60 * (D.k - (b + 1)) + 60 := by wr_omega
    have hl1 : a * D.k + b < D.slDM.length := by
      rw [TreeDecomp.length_slDM]; wr_nlinarith
    have e1 := D.getElem_slDM ha hhi hl1
    sep_step
    · sep_step
      · rw [e1] at hcond_1
        have hnext : mlRowPre D a (b + 1) = mlRowPre D a b ++ [(a, b)] := by
          rw [mlRowPre_succ, ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond, hcond_1⟩)]
        have hlen : 2 * (mlRowPre D a b).length + 2 ≤ L := by wr_omega
        have hxl0 : (mlRowPre D a b).length + (mlRowPre D a b).length <
            (mlEdgeCells o (mlRowPre D a b) ++
              List.replicate (L - 2 * (mlRowPre D a b).length) 0).length := by simp; wr_omega
        have hxl1 : (mlRowPre D a b).length + (mlRowPre D a b).length + 1 <
            ((mlEdgeCells o (mlRowPre D a b) ++
              List.replicate (L - 2 * (mlRowPre D a b).length) 0).set
                ((mlRowPre D a b).length + (mlRowPre D a b).length) (o + a)).length := by
          simp; wr_omega
        sep_step
        sep_step
        sep_step
        · have hlc : (mlRowPre D a b).length + (mlRowPre D a b).length =
              (mlEdgeCells o (mlRowPre D a b)).length := by simp; wr_omega
          rw [hlc, set_two_zeros _ _ _ _ (by wr_omega), hnext, mlEdgeCells_append]
          simp only [mlEdgeCells, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append, List.length_singleton, List.append_assoc]
          congr 2
      · rw [e1] at hcond_1
        have hnext : mlRowPre D a (b + 1) = mlRowPre D a b := by
          rw [mlRowPre_succ, ite_eq_right (fun h => hcond_1 h.2)]; simp
        rw [hnext]
        sep_run
    · have hnext : mlRowPre D a (b + 1) = mlRowPre D a b := by
        rw [mlRowPre_succ, ite_eq_right (fun h => by wr_omega)]; simp
      rw [hnext]
      sep_run
  · sep_step

/-! ## All the rows -/

/-- The tree edges of the rows `0, …, a - 1`. -/
noncomputable def mlEdgesPre (D : TreeDecomp) (a : ℕ) : List (ℕ × ℕ) :=
  (List.range a).flatMap D.sortedRow

lemma mlEdgesPre_succ (D : TreeDecomp) (a : ℕ) :
    mlEdgesPre D (a + 1) = mlEdgesPre D a ++ D.sortedRow a := by
  simp [mlEdgesPre, List.range_succ, List.flatMap_append]

lemma length_sortedRow_le (D : TreeDecomp) (a : ℕ) : (D.sortedRow a).length ≤ D.k :=
  length_mlRowPre_le D a D.k

lemma length_mlEdgesPre_le (D : TreeDecomp) (a : ℕ) : (mlEdgesPre D a).length ≤ a * D.k := by
  induction a with
  | zero => simp [mlEdgesPre]
  | succ a ih =>
    rw [mlEdgesPre_succ, List.length_append, Nat.succ_mul]
    have := length_sortedRow_le D a
    wr_omega

lemma mlEdgesPre_k (D : TreeDecomp) (n : ℕ) : mlEdgesPre D D.k = (D.sorted n).treeEdges := rfl

/-- Write the tree edges of all rows, moved by `o`. -/
wram_def mlEdgesOut (er : ℕ) (dm, K, o, oe) {
  q := 0
  for a in 0 .. K {
    c := er(dm, K, a, o, oe + q + q)
    q := q + c
    c := 0
  }
  return q
}

/-- The spec of `mlEdgesOut` on `(D, o, L)`: the area at `oe` has `L ≥ 2 |V(T)|²` zeros, and gets
the cells of the tree edges of `TreeDecomp.sorted` in front, moved by `o`. The result is the
number of edges. -/
def mlEdgesOutSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ) where
  pre := fun (D, o, L) args => ⨆ (dm : ℕ) (oe : ℕ),
    ⌜args = [dm, D.k, o, oe] ∧ 2 * (D.k * D.k) ≤ L ∧ D.k * D.k < 2 ^ w ∧
      o + D.k < 2 ^ w ∧ oe + L < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list dm D.slDM * Assn.list oe (List.replicate L 0)
  post := fun (D, o, L) args r => ⨆ (dm : ℕ) (oe : ℕ),
    ⌜args = [dm, D.k, o, oe] ∧ r = (mlEdgesPre D D.k).length⌝ *
      Assn.list dm D.slDM *
      Assn.list oe (mlEdgeCells o (mlEdgesPre D D.k) ++
        List.replicate (L - 2 * (mlEdgesPre D D.k).length) 0)

theorem mlEdgesOut_meets {w : ℕ} {p : Program} {f er : ℕ}
    (hp : p.procs[f]? = some (mlEdgesOut er))
    (her : Meets w p er ((mlEdgeRowSpec w).withCost fun x _ => 70 * x.1.k + 30)) :
    Meets w p f ((mlEdgesOutSpec w).withCost fun x _ => x.1.k * (70 * x.1.k + 60) + 30) := by
  sep_enter ⟨D, o, L⟩ with hL hw ho hwo hw1
  sep_apply (show Assn.list oe (List.replicate L 0) =
    Assn.list oe (mlEdgeCells o (mlEdgesPre D 0) ++
      List.replicate (L - 2 * (mlEdgesPre D 0).length) 0) by simp [mlEdgesPre, mlEdgeCells])
  sep_step
  sep_for fun a => ⟨[dm, D.k, o, oe, (mlEdgesPre D a).length, a, 0], a ≤ D.k,
    (70 * D.k + 50) * (D.k - a) + 10,
    [Assn.list dm D.slDM,
      Assn.list oe (mlEdgeCells o (mlEdgesPre D a) ++
        List.replicate (L - 2 * (mlEdgesPre D a).length) 0)]⟩
  · have hle := length_mlEdgesPre_le D a
    have hrow := length_sortedRow_le D a
    have hmul : (a + 1) * D.k ≤ D.k * D.k := Nat.mul_le_mul_right _ (by wr_omega)
    have hexp : (a + 1) * D.k = a * D.k + D.k := by ring
    have hc : (70 * D.k + 50) * (D.k - a) = (70 * D.k + 50) * (D.k - (a + 1)) + (70 * D.k + 50) := by
      rw [show D.k - a = D.k - (a + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    have hcl : (mlEdgeCells o (mlEdgesPre D a)).length = (mlEdgesPre D a).length +
        (mlEdgesPre D a).length := by simp; wr_omega
    sep_apply (Assn.list_append oe (mlEdgeCells o (mlEdgesPre D a))
      (List.replicate (L - 2 * (mlEdgesPre D a).length) 0))
    rw [hcl]
    sep_step from ((D, a, o, L - 2 * (mlEdgesPre D a).length) : TreeDecomp × ℕ × ℕ × ℕ)
    sep_apply (Assn.list_append oe (mlEdgeCells o (mlEdgesPre D a))
      (mlEdgeCells o (D.sortedRow a) ++
        List.replicate (L - 2 * (mlEdgesPre D a).length - 2 * (D.sortedRow a).length) 0)).symm
    sep_step
    sep_step
    all_goals first
      | (rw [mlEdgesPre_succ, mlEdgeCells_append, List.append_assoc, List.length_append,
          show L - 2 * (mlEdgesPre D a).length - 2 * (D.sortedRow a).length =
            L - 2 * ((mlEdgesPre D a).length + (D.sortedRow a).length) by wr_omega])
      | (rw [mlEdgesPre_succ, List.length_append]; wr_omega)
      | wr_omega
  · sep_step

end MinorDecomp
