module

public import MinorDecomp.Lean.UnbrLeanCutAux
public import MinorDecomp.Lean.UnbrLeanCutNum
import MinorDecomp.Wram.FastArithHook

/-!
# The marks of `N[O]` and `N(O)` (for Lemma 15.22)

For the big bag, Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) uses
Lemma 15.17, which gives a set `O` such that `(O ∪ N(O), V(G) \ O, t, t)` is a non-`k`-lean-witness.
To go on as for the small bags, we need the marks of `R = O ∪ N(O)` and of
`S = R ∩ (V(G) \ O) = N(O)`. `slNbrMarks` numbers `N[O]` with `O` first (`alNum` of Lemma 15.18),
marks the whole list in `R` and its part after `O` in `S`, and clears the numbers (`alClear`).

* `slMarkRange` marks the entries `lo, …, hi - 1` of a list.
* `toFinset_drop_alNumList`: the part of the numbering list after `O` is `N(O)`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Marking a range of a list -/

lemma toFinset_drop_take_succ {L : List ℕ} {lo j : ℕ} (hlo : lo ≤ j) (hj : j < L.length) :
    ((L.take (j + 1)).drop lo).toFinset = insert L[j] ((L.take j).drop lo).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.drop_append_of_le_length (by simp; wr_omega), List.toFinset_append]
  ext v; simp [or_comm]

/-- `slMarkRange` marks `L[lo], …, L[hi - 1]` at `m`. -/
wram_def slMarkRange (m, vl, lo, hi) {
  for j in lo .. hi {
    mem[m + mem[vl + j]] := 1
  }
  return 0
}

/-- The spec of `slMarkRange` on `(n, X, L, vr, lo, hi)`. -/
def slMarkRangeSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, X, L, vr, lo, hi) args => ⨆ (m : ℕ) (vl : ℕ),
    ⌜args = [m, vl, lo, hi] ∧ lo ≤ hi ∧ hi ≤ L.length ∧ (∀ x ∈ L, x < n) ∧ hi < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list m (wsMarks n X) * Assn.list vl (L ++ vr)
  post := fun (n, X, L, vr, lo, hi) args _ => ⨆ (m : ℕ) (vl : ℕ),
    ⌜args = [m, vl, lo, hi]⌝ *
    Assn.list m (wsMarks n (X ∪ ((L.take hi).drop lo).toFinset)) * Assn.list vl (L ++ vr)

theorem slMarkRange_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slMarkRange) :
    Meets w p f ((slMarkRangeSpec w).withCost fun x _ =>
      20 * (x.2.2.2.2.2 - x.2.2.2.2.1) + 20) := by
  sep_enter ⟨n, X, L, vr, lo, hi⟩ with hlo hhi hLn hw hw1
  sep_apply (show Assn.list m (wsMarks n X) =
    Assn.list m (wsMarks n (X ∪ ((L.take lo).drop lo).toFinset)) by simp)
  sep_for fun j => ⟨[m, vl, lo, hi, j], lo ≤ j ∧ j ≤ hi, 10 * (hi - j) + 5,
    [Assn.list m (wsMarks n (X ∪ ((L.take j).drop lo).toFinset)), Assn.list vl (L ++ vr)]⟩
  · have hj : j < L.length := by wr_omega
    have hget : (L ++ vr)[j]'(by simp; wr_omega) = L[j] := List.getElem_append_left hj
    have hx : L[j] < (wsMarks n (X ∪ ((L.take j).drop lo).toFinset)).length := by
      rw [length_wsMarks]; exact hLn _ (List.getElem_mem hj)
    sep_step
    rw [hget, wsMarks_set_one, toFinset_drop_take_succ hinv hj, Finset.union_insert]
  · sep_run

/-! ## The part of the numbering list after `O` -/

/-- A neighbour of a vertex is a vertex. -/
lemma adj_snd_lt {G : Graph} (hG : G.IsValid) {u x : ℕ} (h : G.adj.Adj u x) : x < G.n := by
  obtain ⟨-, e, he, hj⟩ := h
  have := hG e he
  rcases hj with ⟨-, h2⟩ | ⟨h1, -⟩
  · rw [← h2]; exact this.2
  · rw [← h1]; exact this.1

/-- The numbering list of `N[O]` starts with `O`, and its part after `O` is `N(O)`. -/
lemma toFinset_drop_alNumList {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl : List ℕ} (hCl : Cl.Nodup) (hCn : ∀ c ∈ Cl, c < G.n) :
    ((alNumList N Cl Cl.length).drop Cl.length).toFinset = G.setNbr Cl.toFinset := by
  have hpre := prefix_alNumList N Cl Cl.length
  have hnd := nodup_alNumList N hCl Cl.length
  obtain ⟨D, hD⟩ := hpre
  have hdrop : (alNumList N Cl Cl.length).drop Cl.length = D := by
    rw [← hD, List.drop_left]
  rw [hdrop]
  ext x
  rw [List.mem_toFinset]
  have hmem := mem_alNumList_final (x := x) hG hN hCn
  rw [← hD] at hnd hmem
  rw [List.nodup_append] at hnd
  constructor
  · intro hx
    have hxL : x ∈ Cl ++ D := List.mem_append_right _ hx
    rcases Finset.mem_union.mp (hmem.mp hxL) with h | h
    · exact absurd hx (fun hxD => hnd.2.2 x (List.mem_toFinset.mp h) x hxD rfl)
    · exact h
  · intro hx
    have hxL := hmem.mpr (Finset.mem_union_right _ hx)
    rcases List.mem_append.mp hxL with h | h
    · exact absurd (List.mem_toFinset.mpr h) (Finset.mem_sdiff.mp hx).2
    · exact h

/-! ## The marks of `N[O]` and `N(O)` -/

/-- `slNbrMarks` marks `O ∪ N(O)` at `mR` and `N(O)` at `mS`, for the list `Cl` of `O` at `cP`. -/
wram_def slNbrMarks (num mr clr : ℕ) (o, nb, nm, cP, r, vl, mR, mS) {
  c := num(o, nb, nm, cP, r, vl)
  x := mr(mR, vl, 0, c)
  x := mr(mS, vl, r, c)
  x := clr(nm, vl, c)
  return 0
}

/-- The argument of `slNbrMarks`: the graph, its adjacency lists, the list `Cl` of `O` and what
follows it in its array, and the scratch array for the numbering list. -/
structure SlNbrArg where
  G : Graph
  N : ℕ → List ℕ
  Cl : List ℕ
  cb : List ℕ
  vb : List ℕ

/-- The spec of `slNbrMarks`. The scratch array `vl` needs `n` cells. -/
def slNbrMarksSpec (w : ℕ) : Spec SlNbrArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (cP : ℕ) (vl : ℕ) (mR : ℕ) (mS : ℕ),
    ⌜args = [o, nb, nm, cP, x.Cl.length, vl, mR, mS] ∧ x.G.IsValid ∧ x.G.IsAdjList x.N ∧
      x.Cl.Nodup ∧ (∀ c ∈ x.Cl, c < x.G.n) ∧ x.G.n ≤ x.vb.length ∧ x.vb.length < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list nm (wsMarks x.G.n ∅) * Assn.list cP (x.Cl ++ x.cb) *
      Assn.list vl x.vb * Assn.list mR (wsMarks x.G.n ∅) * Assn.list mS (wsMarks x.G.n ∅)
  post x args _ := ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (cP : ℕ) (vl : ℕ) (mR : ℕ) (mS : ℕ)
      (vb' : List ℕ),
    ⌜args = [o, nb, nm, cP, x.Cl.length, vl, mR, mS] ∧ vb'.length = x.vb.length⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list nm (wsMarks x.G.n ∅) * Assn.list cP (x.Cl ++ x.cb) *
      Assn.list vl vb' *
      Assn.list mR (wsMarks x.G.n (x.Cl.toFinset ∪ x.G.setNbr x.Cl.toFinset)) *
      Assn.list mS (wsMarks x.G.n (x.G.setNbr x.Cl.toFinset))

/-- The cost of `slNbrMarks`: `O(∑_{u ∈ O} deg(u) + n)`. -/
def slNbrMarksCost (x : SlNbrArg) : ℕ := alNumCost x.N x.Cl + 60 * x.G.n + 120

theorem slNbrMarks_meets {w : ℕ} {p : Program} {f num mr clr : ℕ}
    (hp : p.procs[f]? = some (slNbrMarks num mr clr))
    (hnum : Meets w p num ((alNumSpec w).withCost fun x _ => alNumCost x.2.1 x.2.2.1))
    (hmr : Meets w p mr ((slMarkRangeSpec w).withCost fun x _ =>
      20 * (x.2.2.2.2.2 - x.2.2.2.2.1) + 20))
    (hclr : Meets w p clr ((alClearSpec w).withCost fun x _ => 20 * x.2.1.length + 15)) :
    Meets w p f ((slNbrMarksSpec w).withCost fun x _ => slNbrMarksCost x) := by
  sep_enter ⟨G, N, Cl, cb, vb⟩ with hG hN hCl hCn hvn hvw hw
  have hNn : ∀ x < G.n, ∀ y ∈ N x, y < G.n := fun x hx y hy =>
    adj_snd_lt hG (((hN x hx).2 y).mp hy)
  have hLnd := nodup_alNumList N hCl Cl.length
  have hLn : ∀ x ∈ alNumList N Cl Cl.length, x < G.n := fun x hx => by
    rcases Finset.mem_union.mp ((mem_alNumList_final hG hN hCn).mp hx) with h | h
    · exact hCn x (List.mem_toFinset.mp h)
    · obtain ⟨-, u, -, hux⟩ := (Graph.mem_setNbr hG).mp h
      exact adj_snd_lt hG hux
  have hLlen : (alNumList N Cl Cl.length).length ≤ G.n := by
    have := List.toFinset_card_of_nodup hLnd
    rw [← this]
    exact le_trans (Finset.card_le_card (fun x hx => Finset.mem_range.mpr
      (hLn x (List.mem_toFinset.mp hx)))) (by simp)
  have hClL : Cl.length ≤ (alNumList N Cl Cl.length).length :=
    (prefix_alNumList N Cl Cl.length).length_le
  have hLw : (alNumList N Cl Cl.length).length < 2 ^ w := by wr_omega
  sep_step from (G.n, N, Cl, cb, vb)
  subst hc
  sep_step from (G.n, (∅ : Finset ℕ), alNumList N Cl Cl.length,
    vb.drop (alNumList N Cl Cl.length).length, 0, (alNumList N Cl Cl.length).length)
  sep_step from (G.n, (∅ : Finset ℕ), alNumList N Cl Cl.length,
    vb.drop (alNumList N Cl Cl.length).length, Cl.length, (alNumList N Cl Cl.length).length)
  sep_step from (G.n, alNumList N Cl Cl.length, vb.drop (alNumList N Cl Cl.length).length)
  rw [List.take_length, List.drop_zero, Finset.empty_union, Finset.empty_union,
    toFinset_drop_alNumList hG hN hCl hCn]
  have hRe : (alNumList N Cl Cl.length).toFinset = Cl.toFinset ∪ G.setNbr Cl.toFinset := by
    ext x; rw [List.mem_toFinset]; exact mem_alNumList_final hG hN hCn
  rw [hRe]
  sep_run
  simp only [slNbrMarksCost]
  wr_omega

end MinorDecomp
