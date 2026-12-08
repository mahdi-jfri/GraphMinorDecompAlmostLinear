module

public import MinorDecomp.Lean.Contract
public import MinorDecomp.Lean.Balance
public import MinorDecomp.Dyn.DynamicTD
public import MinorDecomp.Dyn.Automata
public import MinorDecomp.Dyn.WramDynamicTD

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# `[Lean]` (`LeanContract`) Compatibility with `[Dyn2023]` Refinement and Shrinking

Verifies the mathematical width, size, height, and linear-time compatibility of replacing
Bodlaender's algorithm `[Bod96]` with Korhonen's `h`-lean tree decomposition contract
`LeanContract` (`MinorDecomp/Lean/Contract.lean`) in `[Dyn2023]`:

* **Width (`leanTD_to_shallow_binary`):** Given a valid graph `G` with `¬ G.TreewidthGt w` and an
  `(w + 2)`-lean decomposition `D` of `G` returned by `LeanContract`:
  1. By `lemma_5_3_dichotomy`, every bag of `D` has size `≤ 3 * (w + 1)` (width `≤ 3 * w + 2`).
  2. By `treeDecompToRootedTD` + `bh98_lemma_2_2`, `D` transforms in linear time into a binary
     rooted tree decomposition `D'` of `(G.adj, Finset.range G.n)` of:
     - width `≤ 9 * w + 8` (`= 18 * k + 17` for `refine` Step 2 where `w = 2 * k + 1`, and
       `= 9 * k + 8 ≤ 18 * k + 17` for `shrink` where `w = k`);
     - height `≤ 24 * Nat.log 2 D.k + 25`;
     - node count `m' ≤ 14 * D.k`.
* **Size & linear time (`treeDecomp_k_le_encode_length`, `leanBudget_linear_of_simple_tw`):**
  For every `D` returned by `leanSpec`, `D.k ≤ D.encode.length ≤ leanBudget (C (w + 2)) C' G`.
  Since any simple graph `G` with `¬ G.TreewidthGt w` has `G.m ≤ w * G.n`, the total time and
  output size are bounded linearly in `|V(G)|`:
  `leanBudget (C (w + 2)) C' G ≤ (C (w + 2) + C' * w) * (G.n + 1)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp RootedTD

section LeanCompat

/-- Width parameter maintained when `[Lean]` replaces `[Bod96]` in `[Dyn2023]` (`9(2k+1)+8 = 18k+17`). -/
def leanDynWidth (k : ℕ) : ℕ := 18 * k + 17

/-- The bag count `D.k` of any `TreeDecomp` is strictly bounded by its encoded length `D.encode.length`. -/
theorem treeDecomp_k_le_encode_length (D : TreeDecomp) : D.k ≤ D.encode.length := by
  have hlen : ∀ bs : List (List ℕ), bs.length ≤ (bs.flatMap encList).length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, encList]
      wr_omega
  unfold TreeDecomp.encode TreeDecomp.k encLists
  simp only [List.length_append, List.length_cons]
  have := hlen D.bags
  wr_omega

/-- From any `(w + 2)`-lean `TreeDecomp` `D` of a valid graph `G` with `¬ G.TreewidthGt w`,
`lemma_5_3_dichotomy` yields width `≤ 3 * w + 2`, and `[BH98, Lemma 2.2]` (`bh98_lemma_2_2`)
produces a shallow binary `RootedTD` of width `≤ 9 * w + 8`, height `≤ 24 * log₂(D.k) + 25`,
and size `≤ 14 * D.k`. -/
theorem leanTD_to_shallow_binary {G : Graph} {w : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G (w + 2)) (htw : ¬ G.TreewidthGt w) :
    (∀ t : Fin D.k, (D.bag t.1).card ≤ 3 * w + 3) ∧
    ∃ (m' : ℕ) (D' : RootedTD (Fin m')),
      D'.IsRootedTD G.adj (Finset.range G.n) ∧
      D'.tree.IsBinary ∧
      D'.WidthAtMost (9 * w + 8) ∧
      D'.tree.height D'.tree.root ≤ 24 * Nat.log 2 D.k + 25 ∧
      m' ≤ 14 * D.k := by
  have hbag : ∀ t : Fin D.k, (D.bag t.1).card ≤ 3 * w + 3 := by
    rcases lemma_5_3_dichotomy hlean with h | h
    · intro t; have := h t; unfold widthTestBound at this; wr_omega
    · exact absurd h htw
  refine ⟨hbag, ?_⟩
  have hD : D.IsTreeDecomposition G := hlean.1
  have : Nonempty (Fin D.k) := hD.2.2.1.1.nonempty
  let R := treeDecompToRootedTD hD
  have hR : R.IsRootedTD G.adj (Finset.range G.n) := treeDecompToRootedTD_isRootedTD hD
  have hRW : R.WidthAtMost (3 * w + 2) := treeDecompToRootedTD_widthAtMost hD (fun t => by
    have := hbag t; wr_omega)
  obtain ⟨m', D', hD', hbin', hW', hh', hm'⟩ := bh98_lemma_2_2 R hR hRW
  rw [Fintype.card_fin] at hh' hm'
  refine ⟨m', D', hD', hbin', ?_, hh', hm'⟩
  have h9 : 3 * (3 * w + 2) + 2 = 9 * w + 8 := by wr_omega
  rwa [h9] at hW'

/-- Every valid simple graph with a width-`w` tree decomposition has at most `w * G.n` edges
(via top-bag orientation: each edge `uv` is oriented toward whichever endpoint has deeper `top` bag,
and every vertex has at most `w` neighbors in its `top` bag). -/
theorem simple_graph_edges_le_tw_mul_n {G : Graph} {w : ℕ}
    (hsimp : G.IsSimple) (htw : ¬ G.TreewidthGt w) :
    G.m ≤ w * G.n := by
  rw [Graph.treewidthGt_iff_not_exists_widthAtMost, not_not] at htw
  obtain ⟨D, hD, hW⟩ := htw
  let R := treeDecompToRootedTD hD
  have hR : R.IsRootedTD G.adj (Finset.range G.n) := treeDecompToRootedTD_isRootedTD hD
  have hRW : R.WidthAtMost w := treeDecompToRootedTD_widthAtMost hD hW
  -- Orient each simple edge `e = (u, v)` to the endpoint with deeper `topNode`, assigning it
  -- a distinct pair `(x, y)` with `x < G.n`, `y ∈ R.bag (top x) \ {x}`.
  let topN : ℕ → Fin D.k := fun v =>
    if hv : v < G.n then R.topNode hR (Finset.mem_range.mpr hv) else R.tree.root
  let orient : ℕ × ℕ → ℕ × ℕ := fun e =>
    if R.tree.depth (topN e.1) < R.tree.depth (topN e.2) then (e.2, e.1) else (e.1, e.2)
  let target : Finset (ℕ × ℕ) :=
    (Finset.range G.n).biUnion fun x => ((R.bag (topN x)).erase x).image fun y => (x, y)
  have hcard_target : target.card ≤ w * G.n := by
    calc target.card
        ≤ ∑ x ∈ Finset.range G.n, (((R.bag (topN x)).erase x).image fun y => (x, y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ Finset.range G.n, w := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx_lt : x < G.n := Finset.mem_range.mp hx
          have hx_mem : x ∈ R.bag (topN x) := by
            simp only [topN, hx_lt, ↓reduceDIte]
            exact R.topNode_mem_bag hR (Finset.mem_range.mpr hx_lt)
          have hcard_er : ((R.bag (topN x)).erase x).card ≤ w := by
            rw [Finset.card_erase_of_mem hx_mem]
            have := hRW (topN x); wr_omega
          exact le_trans Finset.card_image_le hcard_er
      _ = G.n * w := by simp
      _ = w * G.n := Nat.mul_comm _ _
  -- Show `G.edges.map orient` has no duplicates and lands inside `target`.
  have hinj : ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges, orient e₁ = orient e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hsym : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
      dsimp only [orient] at heq
      split_ifs at heq
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h1, h2]
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [← h1, ← h2]; exact Sym2.eq_swap
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h1, h2]; exact Sym2.eq_swap
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h1, h2]
    have hnd := hsimp.2.2
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem he₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem he₂
    have hget : (G.edges.map fun e => s(e.1, e.2))[i₁]'(by simpa using hi₁) =
        (G.edges.map fun e => s(e.1, e.2))[i₂]'(by simpa using hi₂) := by
      simpa using hsym
    have hi_eq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hnd).mp hget
    subst hi_eq; rfl
  have hmem_target : ∀ e ∈ G.edges, orient e ∈ target := by
    intro e he
    obtain ⟨hu_lt, hv_lt⟩ := hsimp.1 e he
    have hne : e.1 ≠ e.2 := hsimp.2.1 e he
    have hadj : G.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hex : ∃ t : Fin D.k, e.1 ∈ R.bag t ∧ e.2 ∈ R.bag t :=
      hR.2.2.1 e.1 (Finset.mem_range.mpr hu_lt) e.2 (Finset.mem_range.mpr hv_lt) hadj
    have hsh := (sharedBag_iff_mem_deeper_top hR (Finset.mem_range.mpr hu_lt) (Finset.mem_range.mpr hv_lt)).mp hex
    dsimp only [orient]
    simp only [topN, hu_lt, hv_lt, ↓reduceDIte]
    split_ifs at hsh ⊢ with hlt
    · exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_range.mpr hv_lt,
        Finset.mem_image.mpr ⟨e.1, Finset.mem_erase.mpr ⟨hne, by simpa [topN, hv_lt] using hsh⟩, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_range.mpr hu_lt,
        Finset.mem_image.mpr ⟨e.2, Finset.mem_erase.mpr ⟨hne.symm, by simpa [topN, hu_lt] using hsh⟩, rfl⟩⟩
  have hnd_e : G.edges.Nodup := by
    have hmap := hsimp.2.2
    exact List.Nodup.of_map (fun e => s(e.1, e.2)) hmap
  have hnd_img : (G.edges.map orient).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hinj a ha b hb h) hnd_e
  have hsub : (G.edges.map orient).toFinset ⊆ target := fun p hp => by
    rw [List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨e, he, rfl⟩
    exact hmem_target e he
  calc G.m = G.edges.length := rfl
    _ = (G.edges.map orient).length := (List.length_map _).symm
    _ = (G.edges.map orient).toFinset.card := (List.toFinset_card_of_nodup hnd_img).symm
    _ ≤ target.card := Finset.card_le_card hsub
    _ ≤ w * G.n := hcard_target

/-- Linear time and output-size bound of `LeanContract` on any simple graph of treewidth `≤ w`:
`leanBudget (C (w + 2)) C' G ≤ (C (w + 2) + C' * (w + 1)) * (G.n + 1)`. -/
theorem leanBudget_linear_of_simple_tw {G : Graph} {w : ℕ} (C : ℕ → ℕ) (C' : ℕ)
    (hsimp : G.IsSimple) (htw : ¬ G.TreewidthGt w) :
    leanBudget (C (w + 2)) C' G ≤ (C (w + 2) + C' * (w + 1)) * (G.n + 1) := by
  have hm := simple_graph_edges_le_tw_mul_n hsimp htw
  unfold leanBudget
  have h1 : G.m + 1 ≤ (w + 1) * (G.n + 1) := by wr_nlinarith
  have h2 : C' * (G.m + 1) ≤ C' * ((w + 1) * (G.n + 1)) := Nat.mul_le_mul_left C' h1
  have h3 : (C (w + 2) + C' * (w + 1)) * (G.n + 1) =
      C (w + 2) * (G.n + 1) + C' * ((w + 1) * (G.n + 1)) := by ring
  wr_omega

end LeanCompat

end MinorDecomp.Dyn
