module

public import MinorDecomp.Lean.UnbrLeanLeafRun
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# All the leaves of Main Lemma 4.9

`mlLeaves` runs `mlLeafRun` on every leaf of the star decomposition of Lemma 15.12, one after the
other. Leaf `i` gets the next free node numbers, so the nodes of its decomposition follow those of
the leaves before it. This is the order of `mergeTD` (Lemma 15.8): after the loop, the bag area
holds the bags of the leaves of `mergeTD`, and the edge area holds all its tree edges.

The cost is `|Xs| · mlLeafRunCost s k P`, so `s^{O(k)} · n` (there are at most `n` leaves).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The cells of the bags of the leaves, in the order of `mergeTD`. -/
def mlBagCells (Ls : List (List ℕ × TreeDecomp × ℕ)) : List ℕ :=
  (Ls.flatMap mgBags).flatMap encList

lemma mlBagCells_append (Ls : List (List ℕ × TreeDecomp × ℕ)) (L : List ℕ × TreeDecomp × ℕ) :
    mlBagCells (Ls ++ [L]) = mlBagCells Ls ++ (mgBags L).flatMap encList := by
  simp [mlBagCells, List.flatMap_append]

lemma length_mlEntryEdges (o : ℕ) (L : List ℕ × TreeDecomp × ℕ) :
    (mlEntryEdges o L).length = L.2.1.treeEdges.length + 1 := by
  simp [mlEntryEdges]

/-- Run one leaf after the other. -/
wram_def mlLeaves (lr : ℕ) (st, ofs, rm, xm, o, nb, nl, ys, am, ge, s, k, P, W, ob, oe, rv) {
  qb := 0
  qe := 0
  ne := 0
  oc := 1
  i := 0
  K := 0
  while i < nl {
    K := lr(st, ofs, rm, xm, o, nb, i, ys, am, ge, s, k, P, W, ob + qb, oe + qe, oc, rv)
    qb := qb + mem[rv + 1]
    qe := qe + mem[rv + 2] + mem[rv + 2] + 2
    ne := ne + mem[rv + 2] + 1
    oc := oc + K
    i := i + 1
    K := 0
  }
  mem[rv] := qb
  mem[rv + 1] := ne
  mem[rv + 2] := oc
  mem[rv + 3] := 0
  return oc
}

/-- The argument of `mlLeaves`: as for `mlLeafRun`, without the leaf. -/
structure MlLeavesArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  P : ℕ
  R : Finset ℕ
  Xs : List (List ℕ)
  rem : List ℕ
  T₁ : List ℕ
  T₂ : List ℕ
  Lb : ℕ
  Le : ℕ
  rv0 : List ℕ

/-- The spec of `mlLeaves`. Post: one entry for each leaf, with the facts `MlLeafOK`. The bag area
holds `mlBagCells Ls`, the edge area holds the tree edges `mergeEdges Ls 1` of `mergeTD`, and
`rv` holds the number of cells of the bags, the number of tree edges and the number of nodes `1 + Σ |V(Tᵢ)|`, which is also the result. -/
def mlLeavesSpec (w : ℕ) : Spec MlLeavesArg where
  pre := fun x args => ⨆ (st : ℕ) (ofs : ℕ) (rm : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (ys : ℕ) (am : ℕ)
      (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ),
    ⌜args = [st, ofs, rm, xm, o, nb, x.Xs.length, ys, am, ge, x.s, x.k, x.P, W, ob, oe, rv] ∧
      x.G.IsAdjList x.N ∧
      (starTD (lpRoot x.G.n x.R) (lpLeaves x.Xs x.rem)).IsTreeDecomposition x.G ∧
      (∀ i < x.Xs.length, ∀ v ∈ x.Xs.getD i [], v < x.G.n) ∧
      (∀ i < x.Xs.length, (x.Xs.getD i []).Nodup) ∧
      (∀ i < x.Xs.length, (x.Xs.getD i []).length < x.s) ∧ x.rem.length = x.G.n ∧ 1 ≤ x.k ∧
      x.k ≤ x.s ∧ 2 * bagPot x.k (Finset.range x.s) + 1 ≤ x.P ∧ x.rv0.length = 4 ∧
      x.Xs.length * (x.P * x.s) ≤ x.Lb ∧ x.Xs.length * (2 * (x.P * x.P) + 2) ≤ x.Le ∧
      W + mlZ x.s (x.s * x.s) x.P x.s x.k < 2 ^ w ∧ MlWords w x.s x.P x.s x.k ∧
      ge + (2 * (x.s * x.s) + 2) < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧ oe + x.Le < 2 ^ w ∧
      1 + x.Xs.length * x.P < 2 ^ w ∧ rv + 4 < 2 ^ w ∧ x.Xs.length + 2 < 2 ^ w⌝ *
    Assn.list st (x.Xs.flatten ++ x.T₁) * Assn.list ofs (lpOfs x.Xs ++ x.T₂) *
      Assn.list rm x.rem * Assn.list xm (wsMarks x.G.n x.R) * Assn.adj o nb x.G.n x.N *
      Assn.list ys (List.replicate x.s 0) * Assn.list am (List.replicate x.s 0) *
      Assn.list ge (List.replicate (2 * (x.s * x.s) + 2) 0) *
      Assn.list W (List.replicate (mlZ x.s (x.s * x.s) x.P x.s x.k) 0) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0) *
      Assn.list rv x.rv0
  post := fun x args r => ⨆ (st : ℕ) (ofs : ℕ) (rm : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (ys : ℕ)
      (am : ℕ) (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ) (Ls : List (List ℕ × TreeDecomp × ℕ)),
    ⌜args = [st, ofs, rm, xm, o, nb, x.Xs.length, ys, am, ge, x.s, x.k, x.P, W, ob, oe, rv] ∧
      Ls.length = x.Xs.length ∧
      (∀ j (hj : j < Ls.length), MlLeafOK x.N x.k x.R ((lpLeaves x.Xs x.rem).getD j []) Ls[j]) ∧
      r = 1 + (mgKs Ls).sum ∧ (mlBagCells Ls).length ≤ x.Xs.length * (x.P * x.s) ∧
      (mergeEdges Ls 1).length ≤ x.Xs.length * (x.P * x.P + 1) ∧
      (mgKs Ls).sum ≤ x.Xs.length * x.P⌝ *
    Assn.list st (x.Xs.flatten ++ x.T₁) * Assn.list ofs (lpOfs x.Xs ++ x.T₂) *
      Assn.list rm x.rem * Assn.list xm (wsMarks x.G.n x.R) * Assn.adj o nb x.G.n x.N *
      Assn.list ys (List.replicate x.s 0) * Assn.list am (List.replicate x.s 0) *
      Assn.list ge (List.replicate (2 * (x.s * x.s) + 2) 0) *
      Assn.list W (List.replicate (mlZ x.s (x.s * x.s) x.P x.s x.k) 0) *
      Assn.list ob (mlBagCells Ls ++ List.replicate (x.Lb - (mlBagCells Ls).length) 0) *
      Assn.list oe (edgeCells (mergeEdges Ls 1) ++
        List.replicate (x.Le - 2 * (mergeEdges Ls 1).length) 0) *
      Assn.list rv [(mlBagCells Ls).length, (mergeEdges Ls 1).length, 1 + (mgKs Ls).sum, 0]

set_option maxHeartbeats 4000000 in
theorem mlLeaves_meets {w : ℕ} {p : Program} {f lr : ℕ} (hp : p.procs[f]? = some (mlLeaves lr))
    (hlr : Meets w p lr ((mlLeafRunSpec w).withCost fun x _ => mlLeafRunCost x.s x.k x.P)) :
    Meets w p f ((mlLeavesSpec w).withCost fun x _ =>
      x.Xs.length * (mlLeafRunCost x.s x.k x.P + 80) + 60) := by
  sep_enter x with hN hT hXn hnd hsz hrem hk hks hP hrv hLb hLe hW hMW hge hob hoe hoc hrvw hnl
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_while (fun (a : List (List ℕ × TreeDecomp × ℕ) × List ℕ) =>
    (⟨[st, ofs, rm, xm, o, nb, x.Xs.length, ys, am, ge, x.s, x.k, x.P, W, ob, oe, rv,
        (mlBagCells a.1).length, 2 * (mergeEdges a.1 1).length, (mergeEdges a.1 1).length,
        1 + (mgKs a.1).sum, a.1.length, 0],
      a.1.length ≤ x.Xs.length ∧
        (∀ j (hj : j < a.1.length),
          MlLeafOK x.N x.k x.R ((lpLeaves x.Xs x.rem).getD j []) a.1[j]) ∧
        (mlBagCells a.1).length ≤ a.1.length * (x.P * x.s) ∧
        (mergeEdges a.1 1).length ≤ a.1.length * (x.P * x.P + 1) ∧
        (mgKs a.1).sum ≤ a.1.length * x.P ∧ a.2.length = 4,
      (x.Xs.length - a.1.length) * (mlLeafRunCost x.s x.k x.P + 80) + 30,
      [Assn.list st (x.Xs.flatten ++ x.T₁), Assn.list ofs (lpOfs x.Xs ++ x.T₂),
        Assn.list rm x.rem, Assn.list xm (wsMarks x.G.n x.R), Assn.adj o nb x.G.n x.N,
        Assn.list ys (List.replicate x.s 0), Assn.list am (List.replicate x.s 0),
        Assn.list ge (List.replicate (2 * (x.s * x.s) + 2) 0),
        Assn.list W (List.replicate (mlZ x.s (x.s * x.s) x.P x.s x.k) 0),
        Assn.list ob (mlBagCells a.1 ++ List.replicate (x.Lb - (mlBagCells a.1).length) 0),
        Assn.list oe (edgeCells (mergeEdges a.1 1) ++
          List.replicate (x.Le - 2 * (mergeEdges a.1 1).length) 0),
        Assn.list rv a.2]⟩ : SInv))
    (fun a => x.Xs.length - a.1.length) from ([], x.rv0) with ⟨Ls, rvc⟩
  · have hi1 : (Ls.length + 1) * (x.P * x.s) ≤ x.Xs.length * (x.P * x.s) :=
      Nat.mul_le_mul_right _ hcond
    have hi2 : (Ls.length + 1) * (x.P * x.P + 1) ≤ x.Xs.length * (x.P * x.P + 1) :=
      Nat.mul_le_mul_right _ hcond
    have hi3 : (Ls.length + 1) * x.P ≤ x.Xs.length * x.P := Nat.mul_le_mul_right _ hcond
    have e1 : (Ls.length + 1) * (x.P * x.s) = Ls.length * (x.P * x.s) + x.P * x.s := by ring
    have e2 : (Ls.length + 1) * (x.P * x.P + 1) = Ls.length * (x.P * x.P + 1) + (x.P * x.P + 1) := by
      ring
    have e3 : (Ls.length + 1) * x.P = Ls.length * x.P + x.P := by ring
    have e4 : x.Xs.length * (2 * (x.P * x.P) + 2) = 2 * (x.Xs.length * (x.P * x.P + 1)) := by ring
    have hLb' : x.P * x.s ≤ x.Lb - (mlBagCells Ls).length := by wr_omega
    have hLe' : 2 * (x.P * x.P) + 2 ≤ x.Le - 2 * (mergeEdges Ls 1).length := by wr_omega
    have hoc' : 1 + (mgKs Ls).sum + x.P < 2 ^ w := by wr_omega
    have hob' : ob + (mlBagCells Ls).length + (x.Lb - (mlBagCells Ls).length) < 2 ^ w := by wr_omega
    have hoe' : oe + 2 * (mergeEdges Ls 1).length + (x.Le - 2 * (mergeEdges Ls 1).length) <
        2 ^ w := by wr_omega
    have hiw : Ls.length + 2 < 2 ^ w := by wr_omega
    have hXn' := hXn _ hcond
    have hnd' := hnd _ hcond
    have hsz' := hsz _ hcond
    sep_apply (Assn.list_append ob (mlBagCells Ls)
      (List.replicate (x.Lb - (mlBagCells Ls).length) 0))
    sep_apply (Assn.list_append oe (edgeCells (mergeEdges Ls 1))
      (List.replicate (x.Le - 2 * (mergeEdges Ls 1).length) 0))
    rw [length_edgeCells]
    sep_step from (⟨x.G, x.N, x.s, x.k, x.P, x.R, x.Xs, x.rem, Ls.length, x.T₁, x.T₂,
      x.Lb - (mlBagCells Ls).length, x.Le - 2 * (mergeEdges Ls 1).length, 1 + (mgKs Ls).sum, rvc,
      mlKeep x.rem Ls.length (x.Xs.getD Ls.length []) (x.Xs.getD Ls.length []).length⟩ :
      MlLeafRunArg)
    rw [← getD_lpLeaves_mlKeep hcond] at h_1
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    have jb : Assn.list ob (mlBagCells Ls) * Assn.list (ob + (mlBagCells Ls).length)
        ((mgBags L).flatMap encList ++ List.replicate (x.Lb - (mlBagCells Ls).length -
          ((mgBags L).flatMap encList).length) 0) =
        Assn.list ob (mlBagCells (Ls ++ [L]) ++
          List.replicate (x.Lb - (mlBagCells (Ls ++ [L])).length) 0) := by
      rw [mlBagCells_append, List.append_assoc, Assn.list_append ob (mlBagCells Ls),
        List.length_append, Nat.sub_sub]
    have je : Assn.list oe (edgeCells (mergeEdges Ls 1)) *
        Assn.list (oe + 2 * (mergeEdges Ls 1).length)
          (edgeCells (mlEntryEdges (1 + (mgKs Ls).sum) L) ++
            List.replicate (x.Le - 2 * (mergeEdges Ls 1).length -
              2 * (mlEntryEdges (1 + (mgKs Ls).sum) L).length) 0) =
        Assn.list oe (edgeCells (mergeEdges (Ls ++ [L]) 1) ++
          List.replicate (x.Le - 2 * (mergeEdges (Ls ++ [L]) 1).length) 0) := by
      rw [mergeEdges_append, edgeCells_append', List.append_assoc,
        Assn.list_append oe (edgeCells (mergeEdges Ls 1)), length_edgeCells, List.length_append,
        show x.Le - 2 * (mergeEdges Ls 1).length - 2 * (mlEntryEdges (1 + (mgKs Ls).sum) L).length =
          x.Le - 2 * ((mergeEdges Ls 1).length + (mlEntryEdges (1 + (mgKs Ls).sum) L).length) by
            wr_omega]
    sep_apply jb
    sep_apply je
    have hlenL : (Ls ++ [L]).length = Ls.length + 1 := by simp
    have hbc : (mlBagCells (Ls ++ [L])).length =
        (mlBagCells Ls).length + ((mgBags L).flatMap encList).length := by
      rw [mlBagCells_append, List.length_append]
    have hme : (mergeEdges (Ls ++ [L]) 1).length =
        (mergeEdges Ls 1).length + L.2.1.treeEdges.length + 1 := by
      rw [mergeEdges_append, List.length_append, length_mlEntryEdges]; wr_omega
    have hks' : (mgKs (Ls ++ [L])).sum = (mgKs Ls).sum + L.2.1.k := mgKs_append Ls L
    have hcst : ((x.Xs.length : ℤ) - (Ls.length : ℤ)) * ((mlLeafRunCost x.s x.k x.P : ℤ) + 80) =
        ((x.Xs.length : ℤ) - ((Ls.length + 1 : ℕ) : ℤ)) * ((mlLeafRunCost x.s x.k x.P : ℤ) + 80) +
          ((mlLeafRunCost x.s x.k x.P : ℤ) + 80) := by push_cast; ring
    sep_exists (Ls ++ [L], [L.2.1.k, ((mgBags L).flatMap encList).length,
      L.2.1.treeEdges.length, L.2.2])
    all_goals first
      | (rw [hlenL, hcst]; wr_linarith)
      | (rw [hlenL]; wr_omega)
      | wr_omega
      | skip
    intro j hj
    rw [hlenL] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [List.getElem_append_left hj]; exact hinv_1 j hj
    · simpa [List.getElem_append_right] using h_1
  · have hLn : Ls.length = x.Xs.length := by wr_omega
    obtain ⟨r0, r1, r2, r3, hr4⟩ := ml_list_four hinv_5
    subst hr4
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    all_goals first
      | (rw [hLn]; simp)
      | (rw [← hLn]; assumption)
  all_goals simp [mlBagCells, mergeEdges, mgKs]

end MinorDecomp
