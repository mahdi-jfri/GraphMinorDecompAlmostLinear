module

public import MinorDecomp.Lean.BodlRecBuild
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the improvement step and the last steps of one round

Main Lemma 4.1 (`the:highlevel:bodl`) assumes an algorithm `𝒜` that, given `G`,
`k ≥ 1` and a `(2k, k)`-unbreakable tree decomposition `T` of `G` with adhesion size at most
`2k`, returns a `k`-lean tree decomposition of `G` in time `RT(k) (‖G‖ + ‖T‖)`. Here this is the
spec `impSpec w RT`: the program of Main Lemma 4.1 takes a procedure that meets it as a
hypothesis. The output is written at the start of the work area, of `RT(k) (‖G‖ + ‖T‖)` words.

`bodlTail` is the end of one round: `𝒜`, then Lemma 5.11 (`shrink`) to make the decomposition
small, then a copy to the output area.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The size `‖G‖ + ‖T‖` of the input of the improvement step. -/
def impSize (G : Graph) (T : TreeDecomp) : ℕ := G.size + T.encode.length

/-- The input of the improvement step: the graph, the tree decomposition and `k`. -/
structure ImpArg where
  G : Graph
  T : TreeDecomp
  k : ℕ

/-- **The improvement step `𝒜` of Main Lemma 4.1.** Pre: `G` is simple, `k ≥ 1`, `T` is a
`(2k, k)`-unbreakable tree decomposition of `G` with adhesion size at most `2k`, and the work
area at `W` has `RT(k) (‖G‖ + ‖T‖)` words. Post: a `k`-lean tree decomposition `D` of `G` is
written at `W`; the result is `‖D‖`. -/
def impSpec (w : ℕ) (RT : ℕ → ℕ) : Spec ImpArg where
  pre := fun x args => ⨆ (ge : ℕ) (dd : ℕ) (W : ℕ),
    ⌜args = [ge, x.k, dd, W] ∧ x.G.IsSimple ∧ 1 ≤ x.k ∧ x.T.IsTreeDecomposition x.G ∧
      x.T.IsUnbreakable x.G (2 * x.k) x.k ∧
      (∀ s t : Fin x.T.k, x.T.tree.Adj s t → (x.T.bag s ∩ x.T.bag t).card ≤ 2 * x.k) ∧
      ge + 2 < 2 ^ w ∧ dd + x.T.encode.length < 2 ^ w ∧
      W + RT x.k * impSize x.G x.T < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list dd x.T.encode *
      Assn.list W (List.replicate (RT x.k * impSize x.G x.T) 0)
  post := fun x args r => ⨆ (ge : ℕ) (dd : ℕ) (W : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.k, dd, W] ∧ r = D.encode.length ∧ D.IsLean x.G x.k ∧
      D.encode.length ≤ RT x.k * impSize x.G x.T⌝ *
    Assn.list ge x.G.encode * Assn.list dd x.T.encode * Assn.list W D.encode * Assn.gc

/-- The work area of `shrink` is linear in `‖D‖` and `n`. -/
lemma shZ_le (D : TreeDecomp) (n : ℕ) : shZ D n ≤ 20 * D.encode.length + 2 * n + 10 := by
  have h1 := start_bagFn_take D.bags (le_refl D.bags.length)
  rw [List.take_length] at h1
  have h2 := length_encLists D.bags
  have h3 := length_encPairs D.treeEdges
  have h4 : D.encode.length = (encLists D.bags).length + (encPairs D.treeEdges).length := by
    simp [TreeDecomp.encode]
  unfold shZ tdLoadZ tdLoadA TreeDecomp.k
  wr_omega

/-- The work area of `bodlTail`: the output of `𝒜`, the work area of `shrink`, and its output. -/
def tlZ (R : ℕ) (G : Graph) (T : TreeDecomp) : ℕ :=
  R * impSize G T + (20 * (R * impSize G T) + 2 * G.n + 10) + R * impSize G T

/-- The cost of `bodlTail`. -/
def tlCost (R : ℕ) (G : Graph) (T : TreeDecomp) (k : ℕ) : ℕ :=
  801 * (R * impSize G T) + 20 * G.n + 17 * ((k + 4) * (G.n + 1)) + 700

/-- The end of one round of Main Lemma 4.1: `𝒜` on `T` at `dd` (of `t` words), Lemma 5.11, and
a copy of the result to `ob`. -/
wram_def bodlTail (imp shr cp : ℕ) (ge, k, rt, dd, t, W, ob) {
  n := mem[ge]
  m := mem[ge + 1]
  z := rt * (n + m + t)
  q := imp(ge, k, dd, W)
  s := W + z
  y := s + 20 * z + 2 * n + 10
  r := shr(W, n, s, y)
  q := cp(y, ob, r)
  return r
}

/-- The argument of `bodlTail`: the graph, the unbreakable tree decomposition, `k`, and the size
of the output area. -/
structure TlArg where
  G : Graph
  T : TreeDecomp
  k : ℕ
  L : ℕ

/-- The spec of `bodlTail`. -/
def tlSpec (w : ℕ) (RT : ℕ → ℕ) : Spec TlArg where
  pre := fun x args => ⨆ (ge : ℕ) (dd : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, x.k, RT x.k, dd, x.T.encode.length, W, ob] ∧ x.G.IsSimple ∧ 1 ≤ x.k ∧
      x.T.IsTreeDecomposition x.G ∧ x.T.IsUnbreakable x.G (2 * x.k) x.k ∧
      (∀ s t : Fin x.T.k, x.T.tree.Adj s t → (x.T.bag s ∩ x.T.bag t).card ≤ 2 * x.k) ∧
      (x.k + 4) * (x.G.n + 1) ≤ x.L ∧ ge + 2 < 2 ^ w ∧ dd + x.T.encode.length < 2 ^ w ∧
      impSize x.G x.T < 2 ^ w ∧ W + tlZ (RT x.k) x.G x.T < 2 ^ w ∧ ob + x.L < 2 ^ w ∧
      20 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list dd x.T.encode *
      Assn.list W (List.replicate (tlZ (RT x.k) x.G x.T) 0) * Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (dd : ℕ) (W : ℕ) (ob : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, dd, x.T.encode.length, W, ob] ∧ r = D.encode.length ∧
      D.IsLean x.G x.k ∧ D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode * Assn.list dd x.T.encode *
      Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) * Assn.gc

set_option maxHeartbeats 4000000 in
theorem bodlTail_meets {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f imp shr cp : ℕ}
    (hp : p.procs[f]? = some (bodlTail imp shr cp))
    (himp : Meets w p imp ((impSpec w RT).withCost fun x _ => RT x.k * impSize x.G x.T))
    (hshr : Meets w p shr ((shrinkSpec w).withCost fun x _ => shrinkCost x.D x.G.n))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((tlSpec w RT).withCost fun x _ => tlCost (RT x.k) x.G x.T x.k) := by
  sep_enter x with hG hk hT hTu hTa hL hgew hddw hszw hWw hobw hw1
  wr_set Q := RT x.k * impSize x.G x.T with hQ
  have hsz : impSize x.G x.T = x.G.n + x.G.m + x.T.encode.length := by
    simp [impSize, Graph.size]
  unfold tlZ at hWw ⊢
  sep_apply rb_split W (Q + (20 * Q + 2 * x.G.n + 10)) Q
  sep_apply rb_split W Q (20 * Q + 2 * x.G.n + 10)
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  try subst m
  sep_apply (list_encode_two ge x.G).symm
  sep_step
  rw [← hsz, ← hQ] at hz
  subst z
  sep_step from (⟨x.G, x.T, x.k⟩ : ImpArg)
  all_goals try wr_omega
  all_goals try exact hG
  all_goals try exact hT
  all_goals try exact hTu
  all_goals try exact hTa
  subst q
  have hDl : D.IsLean x.G x.k := ‹_›
  have hDQ : D.encode.length ≤ Q := ‹_›
  sep_step
  sep_step
  have hsh := shZ_le D x.G.n
  sep_apply (show Assn.list (W + Q) (List.replicate (20 * Q + 2 * x.G.n + 10) 0) =
      Assn.list (W + Q) (List.replicate (shZ D x.G.n) 0) *
      Assn.list (W + Q + shZ D x.G.n)
        (List.replicate (20 * Q + 2 * x.G.n + 10 - shZ D x.G.n) 0) by
    rw [← rb_split, show shZ D x.G.n + (20 * Q + 2 * x.G.n + 10 - shZ D x.G.n) =
      20 * Q + 2 * x.G.n + 10 by wr_omega])
  sep_apply (show Assn.list (W + (Q + (20 * Q + 2 * x.G.n + 10))) (List.replicate Q 0) =
      Assn.list (W + Q + 20 * Q + 2 * x.G.n + 10) (List.replicate Q 0) by
    rw [show W + (Q + (20 * Q + 2 * x.G.n + 10)) = W + Q + 20 * Q + 2 * x.G.n + 10 by wr_omega])
  sep_step from (⟨x.G, D, x.k, Q⟩ : ShrinkArg)
  all_goals try wr_omega
  all_goals try exact hDl
  subst y r
  have hD'l : D'.IsLean x.G x.k := ‹_›
  have hD'n : D'.encode.length ≤ (x.k + 4) * (x.G.n + 1) := ‹_›
  sep_apply Assn.list_append (W + Q + 20 * Q + 2 * x.G.n + 10) D'.encode
    (List.replicate (Q - D'.encode.length) 0)
  sep_apply (show Assn.list ob (List.replicate x.L 0) =
      Assn.list ob (List.replicate D'.encode.length 0) *
      Assn.list (ob + D'.encode.length) (List.replicate (x.L - D'.encode.length) 0) by
    rw [← rb_split, show D'.encode.length + (x.L - D'.encode.length) = x.L by wr_omega])
  sep_step from ((D'.encode, List.replicate D'.encode.length 0) : List ℕ × List ℕ)
  all_goals try wr_omega
  all_goals try simp
  sep_apply (Assn.list_append ob D'.encode (List.replicate (x.L - D'.encode.length) 0)).symm
  sep_run
  have hQD : 800 * D.encode.length ≤ 800 * Q := Nat.mul_le_mul_left _ hDQ
  have hD17 : 17 * D'.encode.length ≤ 17 * ((x.k + 4) * (x.G.n + 1)) := Nat.mul_le_mul_left _ hD'n
  have key : RT x.k * impSize x.G x.T + shrinkCost D x.G.n + 17 * D'.encode.length + 66 ≤
      tlCost (RT x.k) x.G x.T x.k := by
    simp only [tlCost, shrinkCost, ← hQ]; wr_omega
  have e1 : ((RT x.k : ℤ) * (impSize x.G x.T : ℤ)) = ((RT x.k * impSize x.G x.T : ℕ) : ℤ) := by
    push_cast; ring
  rw [e1]
  wr_omega
  all_goals (rw [← hsz, ← hQ]; wr_omega)

end MinorDecomp
