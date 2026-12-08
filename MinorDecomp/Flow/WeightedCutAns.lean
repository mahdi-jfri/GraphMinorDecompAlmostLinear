module

public import MinorDecomp.Flow.WeightedCutPick
public import MinorDecomp.Flow.Corollaries
public import MinorDecomp.Flow.MainProof
public import MinorDecomp.Lean.UnbrLeanCutAux
import MinorDecomp.Wram.FastArithHook

/-!
# The facts that the weighted cut program needs

For the weighted minimum cut of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`), the program
`wcCut` (`WeightedCut.lean`) runs `disjointPaths` on the blow-up `wcGraph G w`
(`WeightedCutMath.lean`). This file proves what the program needs to read its answer.

* `markSet_wcMarkF`: the marks written by `wcMarks` are the marks of the copies `wcLift w X`.
* `wc_answer`: with `k = |V(blow-up)| + 1`, the answer of `disjointPaths` is a minimum separator
  `S'` of the blow-up between the copies of `X₁` and the copies of `X₂`. Here no `k` paths can
  exist, since all of `wcLift w X₂` is a separator with at most `|V(blow-up)|` vertices.
* `length_wcEdges_le`: the blow-up has at most `m · N²` edges, with `N` the number of copies.
-/

@[expose] public section

open Finset

namespace MinorDecomp.Flow

/-- The marks of `wcMarks` (`WeightedCutMarks.lean`) for the marks `wsMarks n X` of `X` mark
exactly the copies of the vertices of `X`. -/
lemma markSet_wcMarkF {n : ℕ} {wl : List ℕ} {X : Finset ℕ} (hX : X ⊆ range n) :
    markSet ((List.range (wcOff (wcW wl) n)).map (wcMarkF (wsMarks n X) wl n)) =
      (wcLift (wcW wl) X : Set ℕ) := by
  ext x
  simp only [markSet, Set.mem_ofPred_eq, List.length_map, List.length_range, Finset.mem_coe]
  have hget : ∀ v < n, (wsMarks n X).getD v 0 = if v ∈ X then 1 else 0 := fun v hv => by
    simp [wsMarks, hv]
  constructor
  · rintro ⟨hx, hne⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range,
      wcMarkF] at hne
    obtain ⟨hon, hxc⟩ := wcOwner_spec hx
    rw [hget _ hon] at hne
    have hmem : wcOwner (wcW wl) n x ∈ X := by
      by_contra h
      simp [h] at hne
    exact Finset.mem_biUnion.mpr ⟨_, hmem, hxc⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    have hvn : v < n := Finset.mem_range.mp (hX hv)
    have hxN : x < wcOff (wcW wl) n := lt_of_mem_wcCopies hvn hxv
    refine ⟨hxN, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hxN), List.getElem_map, List.getElem_range,
      wcMarkF, wcOwner_eq hvn hxv, hget _ hvn]
    simp [hv]

/-- The marks `1` of all copies mark all vertices of the blow-up. -/
lemma markSet_wcOnes (N : ℕ) :
    markSet ((List.range N).map fun _ => 1) = (Finset.range N : Set ℕ) := by
  rw [show ((List.range N).map fun _ => 1) = List.replicate N 1 by simp,
    markSet_replicate_one]

/-- The answer of `disjointPaths` on the blow-up, with `k = |V(blow-up)| + 1`, is a minimum
separator `S'` of the blow-up between the copies of `X₁` and the copies of `X₂`, written after
the tag `1` and its length. The answer cannot be `k` paths: the copies of `X₂` form a separator
of at most `|V(blow-up)| < k` vertices. -/
theorem wc_answer {G : Graph} (hG : G.IsValid) {W : ℕ → ℕ} {X₁ X₂ : Finset ℕ}
    (hX₁ : X₁ ⊆ range G.n) (hX₂ : X₂ ⊆ range G.n) {out : List ℕ}
    (h : IsDisjointPathsAnswer (wcGraph G W) ((Finset.range (wcOff W G.n) : Finset ℕ) : Set ℕ)
      ((wcLift W X₁ : Finset ℕ) : Set ℕ) ((wcLift W X₂ : Finset ℕ) : Set ℕ)
      (wcOff W G.n + 1) out) :
    ∃ S As : List ℕ, out = 1 :: encList S ++ encList As ∧ S.Nodup ∧
      (∀ x ∈ S, x < wcOff W G.n) ∧
      (wcGraph G W).IsMinSeparator (wcLift W X₁) (wcLift W X₂) S.toFinset := by
  wr_set H := wcGraph G W
  have hHv : H.IsValid := wcGraph_isValid hG W
  have hXr : wcLift W X₁ ⊆ Finset.range H.n := wcLift_subset_range hX₁
  have hZr : wcLift W X₂ ⊆ Finset.range H.n := wcLift_subset_range hX₂
  rcases isDisjointPathsAnswer_minCut_ordered hHv hXr hZr h with
    ⟨-, hle, -⟩ | ⟨S, As, hSn, -, -, hcard, hsc, -, -, -, hout⟩
  · exfalso
    have := H.minCut_le_n (wcLift W X₁) (wcLift W X₂)
    have hn : H.n = wcOff W G.n := rfl
    wr_omega
  · have hsep : H.IsSeparator (wcLift W X₁) (wcLift W X₂) S.toFinset :=
      (H.separatesComponents_iff_isSeparator hHv hXr hZr).mp hsc
    refine ⟨S, As, hout, hSn, fun x hx => ?_, hsep, fun S' hS' => ?_⟩
    · exact Finset.mem_range.mp (hsep.1 (List.mem_toFinset.mpr hx))
    · rw [hcard]
      exact H.minCut_le_of_separatesComponents
        ((H.separatesComponents_iff_isSeparator hHv hXr hZr).mpr hS')

/-- A vertex `v < n` has at most `N = wcOff w n` copies. -/
lemma wcW_le_wcOff (W : ℕ → ℕ) {n v : ℕ} (hv : v < n) : W v ≤ wcOff W n := by
  have := wcOff_mono W (show v + 1 ≤ n by wr_omega)
  rw [wcOff_succ] at this
  wr_omega

/-- The blow-up has at most `m · N²` edges: each edge `uv` of `G` gives `w(u) · w(v) ≤ N²`
edges. -/
lemma length_wcEdges_le {G : Graph} (hG : G.IsValid) (wl : List ℕ) :
    (wcEdges G (wcW wl)).length ≤ G.m * (wcOff (wcW wl) G.n * wcOff (wcW wl) G.n) := by
  rw [wcEdges_eq]
  have key : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e.1 < G.n ∧ e.2 < G.n) →
      (L.flatMap (wcEdgeE wl)).length ≤
        L.length * (wcOff (wcW wl) G.n * wcOff (wcW wl) G.n) := by
    intro L hL
    induction L with
    | nil => simp
    | cons e L ih =>
      obtain ⟨h1, h2⟩ := hL e (List.mem_cons_self ..)
      have := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
      have hle : (wcEdgeE wl e).length ≤ wcOff (wcW wl) G.n * wcOff (wcW wl) G.n := by
        rw [wcEdgeE, length_wcRowsE]
        exact Nat.mul_le_mul (wcW_le_wcOff _ h1) (wcW_le_wcOff _ h2)
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      wr_omega
  exact key G.edges fun e he => hG e he

end MinorDecomp.Flow
