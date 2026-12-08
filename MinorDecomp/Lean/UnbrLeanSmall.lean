module

public import MinorDecomp.Lean.UnbrLeanTopAux
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.9 for a small graph

In the proof of Main Lemma 4.9 (after Lemma 15.13), a graph with fewer than
`(2s)^{k+2}` vertices is handled by Lemma 15.13 directly. `mlSmall` runs `mlRun` on `G` with the
map `φ = (0, 1, …, n - 1)` and no marked set, and writes the result as `encLists D.bags` and
`encPairs D.treeEdges` for `D = D'.sorted n`, where `D'` is the decomposition of Lemma 15.13.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- With `φ = (0, …, n - 1)`, the bags that `mlRun` writes are those of `D.sorted n`. -/
lemma mlBagsPre_range (D : TreeDecomp) (n : ℕ) :
    mlBagsPre D n (List.range n) D.k = (D.sorted n).bags.flatMap encList := by
  unfold mlBagsPre TreeDecomp.sorted
  rw [List.flatMap_map]
  refine List.flatMap_congr fun u _ => ?_
  unfold mlBag
  congr 1
  conv_rhs => rw [← List.map_id (D.sortedBag n u)]
  refine List.map_congr_left fun v hv => ?_
  have hvn : v < n := by
    unfold TreeDecomp.sortedBag at hv
    exact List.mem_range.mp (List.mem_of_mem_filter hv)
  rw [List.getD_eq_getElem _ _ (by simpa using hvn), List.getElem_range, id]

/-- With the shift `0`, the edges that `mlRun` writes are those of `D.sorted n`. -/
lemma mlEdgeCells_zero (D : TreeDecomp) (n : ℕ) :
    mlEdgeCells 0 (mlEdgesPre D D.k) = edgeCells (D.sorted n).treeEdges := by
  rw [mlEdgesPre_k D n]
  simp [mlEdgeCells, edgeCells]

lemma encLists_sorted (D : TreeDecomp) (n : ℕ) :
    encLists (D.sorted n).bags = D.k :: mlBagsPre D n (List.range n) D.k := by
  have hk := TreeDecomp.sorted_k D n
  simp only [TreeDecomp.k] at hk
  rw [encLists, hk, mlBagsPre_range]
  rfl

lemma encPairs_sorted (D : TreeDecomp) (n : ℕ) :
    encPairs (D.sorted n).treeEdges =
      (mlEdgesPre D D.k).length :: mlEdgeCells 0 (mlEdgesPre D D.k) := by
  rw [mlEdgeCells_zero D n, mlEdgesPre_k D n]
  rfl

lemma set_range_append_zeros (j r : ℕ) (hr : 0 < r) :
    (List.range j ++ List.replicate r 0).set j j = List.range (j + 1) ++ List.replicate (r - 1) 0 := by
  have := set_append_zeros (List.range j) j r hr
  rw [List.length_range] at this
  rw [this, List.range_succ]

/-- The size of the work area of `mlSmall`: the map `φ`, the marks, four cells, and the work area
of `mlRun`. -/
def mlSmallZ (n m P s k : ℕ) : ℕ := n + (n + (4 + mlZ n m P s k))

/-- Main Lemma 4.9 for a small graph: Lemma 15.13 on `G` itself. -/
wram_def mlSmall (rn : ℕ) (ge, n, m, s, k, P, W, ob, oe) {
  am := W + n
  rv := am + n
  W2 := rv + 4
  for j in 0 .. n {
    mem[W + j] := j
  }
  K := rn(ge, n, m, s, k, P, W2, W, am, ob + 1, oe + 1, 0, rv)
  e := mem[rv + 2]
  mem[ob] := K
  mem[oe] := e
  return K
}

/-- The argument of `mlSmall`. -/
structure MlSmallArg where
  G : Graph
  s : ℕ
  k : ℕ
  P : ℕ
  Lb : ℕ
  Le : ℕ

/-- The spec of `mlSmall`. Pre: `G` is simple and `(s, k)`-unbreakable, and
`P > 2 · bagPot k (range n)`. Post: a `k`-lean tree decomposition `D` of `G`, written as
`encLists D.bags` and `encPairs D.treeEdges`; the work area is left as a block. -/
def mlSmallSpec (w : ℕ) : Spec MlSmallArg where
  pre := fun x args => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ),
    ⌜args = [ge, x.G.n, x.G.m, x.s, x.k, x.P, W, ob, oe] ∧ x.G.IsSimple ∧
      x.G.IsUnbreakable x.s x.k ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      2 * bagPot x.k (Finset.range x.G.n) + 1 ≤ x.P ∧ 1 + x.P * (x.G.n + 1) ≤ x.Lb ∧
      1 + 2 * (x.P * x.P) ≤ x.Le ∧ MlWords w x.G.n x.P x.s x.k ∧
      W + mlSmallZ x.G.n x.G.m x.P x.s x.k < 2 ^ w ∧ ge + 2 < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧
      oe + x.Le < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list W (List.replicate (mlSmallZ x.G.n x.G.m x.P x.s x.k) 0) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0)
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.G.n, x.G.m, x.s, x.k, x.P, W, ob, oe] ∧ D.IsLean x.G x.k ∧ r = D.k ∧
      D.k ≤ bagPot x.k (Finset.range x.G.n)⌝ *
    Assn.list ge x.G.encode * Assn.block W (mlSmallZ x.G.n x.G.m x.P x.s x.k) *
      Assn.list ob (encLists D.bags ++ List.replicate (x.Lb - (encLists D.bags).length) 0) *
      Assn.list oe (encPairs D.treeEdges ++
        List.replicate (x.Le - (encPairs D.treeEdges).length) 0)

set_option maxHeartbeats 4000000 in
theorem mlSmall_meets {w : ℕ} {p : Program} {f rn : ℕ} (hp : p.procs[f]? = some (mlSmall rn))
    (hrn : Meets w p rn ((mlRunSpec w).withCost fun x _ => mlRunCost x.H.n x.H.m x.P x.s x.k)) :
    Meets w p f ((mlSmallSpec w).withCost fun x _ =>
      mlRunCost x.G.n x.G.m x.P x.s x.k + 20 * x.G.n + 80) := by
  sep_enter x with hS hunbr hk hks hP hLb hLe hMW hW hge hob hoe
  unfold mlSmallZ at hW ⊢
  sep_step
  sep_apply assn_list_replicate_split W x.G.n _ _ 0 rfl
  rw [← ham]
  sep_step
  sep_apply assn_list_replicate_split am x.G.n _ _ 0 rfl
  rw [← hrv]
  sep_step
  sep_apply assn_list_replicate_split rv 4 _ _ 0 rfl
  sep_apply (show Assn.list W (List.replicate x.G.n 0) =
    Assn.list W (List.range 0 ++ List.replicate (x.G.n - 0) 0) by simp)
  sep_for fun j => ⟨[ge, x.G.n, x.G.m, x.s, x.k, x.P, W, ob, oe, am, rv, rv + 4, j, 0, 0], True,
    10 * (x.G.n - j) + mlRunCost x.G.n x.G.m x.P x.s x.k + 40,
    [Assn.list ge x.G.encode, Assn.list W (List.range j ++ List.replicate (x.G.n - j) 0),
      Assn.list am (List.replicate x.G.n 0), Assn.list rv (List.replicate 4 0),
      Assn.list (rv + 4) (List.replicate (mlZ x.G.n x.G.m x.P x.s x.k) 0),
      Assn.list ob (List.replicate x.Lb 0), Assn.list oe (List.replicate x.Le 0)]⟩
  · sep_step
    rw [set_range_append_zeros _ _ (by wr_omega), Nat.sub_sub]
  · sep_apply (show Assn.list W (List.range x.G.n ++ List.replicate (x.G.n - x.G.n) 0) =
      Assn.list W (List.range x.G.n) by simp)
    sep_apply (show Assn.list am (List.replicate x.G.n 0) = Assn.list am (wsMarks x.G.n ∅) by
      rw [wsMarks_empty])
    sep_apply assn_list_replicate_split ob 1 _ (x.Lb - 1) 0 (by wr_omega)
    sep_apply assn_list_replicate_split oe 1 _ (x.Le - 1) 0 (by wr_omega)
    obtain ⟨h4P, h4w⟩ : 4 * x.P + 4 < 2 ^ w ∧ 15 < 2 ^ w := ⟨hMW.2.1, hMW.2.2.2.2⟩
    sep_step from (⟨x.G, x.s, x.k, x.P, List.range x.G.n, ∅, 0, x.Lb - 1, x.Le - 1,
      List.replicate 4 0⟩ : MlRunArg)
    sep_step
    sep_step
    sep_step
    have hbl : (mlBagsPre D x.G.n (List.range x.G.n) D.k).length + 1 ≤ x.Lb := by
      have := length_mlBagsPre_le D x.G.n (List.range x.G.n) D.k
      have hKn : D.k * (x.G.n + 1) ≤ x.P * (x.G.n + 1) := Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    have hel : 2 * (mlEdgesPre D D.k).length + 1 ≤ x.Le := by
      have := length_mlEdgesPre_le D D.k
      have hKK : D.k * D.k ≤ x.P * x.P := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    have jb : Assn.list ob ((List.replicate 1 0).set 0 D.k) *
        Assn.list (ob + 1) (mlBagsPre D x.G.n (List.range x.G.n) D.k ++
          List.replicate (x.Lb - 1 - (mlBagsPre D x.G.n (List.range x.G.n) D.k).length) 0) =
        Assn.list ob (encLists (D.sorted x.G.n).bags ++
          List.replicate (x.Lb - (encLists (D.sorted x.G.n).bags).length) 0) := by
      rw [encLists_sorted, List.length_cons,
        show x.Lb - ((mlBagsPre D x.G.n (List.range x.G.n) D.k).length + 1) =
          x.Lb - 1 - (mlBagsPre D x.G.n (List.range x.G.n) D.k).length by wr_omega]
      exact (Assn.list_append ob [D.k] _).symm
    have je : Assn.list oe ((List.replicate 1 0).set 0 (mlEdgesPre D D.k).length) *
        Assn.list (oe + 1) (mlEdgeCells 0 (mlEdgesPre D D.k) ++
          List.replicate (x.Le - 1 - 2 * (mlEdgesPre D D.k).length) 0) =
        Assn.list oe (encPairs (D.sorted x.G.n).treeEdges ++
          List.replicate (x.Le - (encPairs (D.sorted x.G.n).treeEdges).length) 0) := by
      rw [encPairs_sorted, List.length_cons, length_mlEdgeCells,
        show x.Le - (2 * (mlEdgesPre D D.k).length + 1) =
          x.Le - 1 - 2 * (mlEdgesPre D D.k).length by wr_omega]
      exact (Assn.list_append oe [(mlEdgesPre D D.k).length] _).symm
    sep_apply jb
    sep_apply je
    sep_apply (Assn.list_le_block (a := rv + 4) (List.length_replicate (n := mlZ x.G.n x.G.m x.P x.s x.k) (a := 0)))
    sep_apply (ml_join_block (a := rv) (b := rv + 4) (n₂ := mlZ x.G.n x.G.m x.P x.s x.k)
      (l := [D.k, (mlBagsPre D x.G.n (List.range x.G.n) D.k).length, (mlEdgesPre D D.k).length,
        mlLastGood D ∅ x.G.n D.k]) rfl rfl)
    sep_apply (ml_join_block (a := am) (b := rv) (n₂ := 4 + mlZ x.G.n x.G.m x.P x.s x.k)
      (l := wsMarks x.G.n ∅) hrv (length_wsMarks _ _))
    sep_apply (ml_join_block (a := W) (b := am) (n₂ := x.G.n + (4 + mlZ x.G.n x.G.m x.P x.s x.k))
      (l := List.range x.G.n) ham List.length_range)
    rw [show x.G.n + (x.G.n + (4 + mlZ x.G.n x.G.m x.P x.s x.k)) =
      mlSmallZ x.G.n x.G.m x.P x.s x.k from rfl]
    sep_step
    all_goals first
      | exact TreeDecomp.sorted_isLean h
      | (rw [TreeDecomp.sorted_k]; wr_omega)

end MinorDecomp
