module

public import MinorDecomp.Nest.DiskPaste
public import MinorDecomp.Nest.Lemma103
public import MinorDecomp.Wall.Strip
public import MinorDecomp.Planar.Statement
public import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The strips of Lemma 10.6 (`lem:strip-cuts`, Disjoint rural strips)

This file defines `DrawnIsolatedStrip`, the strips that **Lemma 10.6** (`\label{lem:strip-cuts}`,
Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026) draws. Lemmas 10.7 (`lem:band-step`) and
8.8 (`lem:disk-split`) use them. Lemma 10.6 is proved in `MinorDecomp/Wall/Lemma106.lean`, on top
of `[GSW, §3.2, Lemma 7.1]` (`MinorDecomp/Wall/Strip.lean`).

## Summary of paper statement

For fixed `p ≥ 5`, compute `a(p), L(p)`. In a `K_p`-minor-free cylinder take one or two disjoint
monotone path families on pairwise disjoint pairs of boundary intervals. On `L(p)` consecutive
cycles each path follows its two orthogonal radial prefixes and its middle lies strictly inward of
those cycles. Given `a(p) * n` paths per family (`n ≥ 2`), find `n` original paths in each and draw
their pairwise disjoint isolated strips after at most `a(p)` nonsociety deletions. All deletions
miss the penultimate cycle and its exterior. For a single family the returned strip can be required
to avoid given pairwise disjoint proper society paths (guards), disjoint from the family, with both
ends outside its two boundary intervals.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Drawn isolated rural strip in `S - Z` -/

/-- A drawn isolated rural strip of `n` surviving original paths `Q 0, …, Q (n - 1)` in `S - Z`
(Lemma 10.6).

* `X', Y'` are the minimal contiguous boundary sub-segments of `X, Y` containing the ends of `Q`,
  with `X'` ordered from `Q 0` to `Q (n - 1)` and `Y'` ordered in reverse path order (from
  `Q (n - 1)` to `Q 0`) so that `X' ++ Y'` is the strip society boundary order.
* `(V_st, E_st)` is the strip subgraph in `S.graph - Z`, containing all paths `Q i` and boundary
  vertices `X' ∪ Y'`, and containing no other society vertices of `S`.
* **Isolation:** every surviving edge of `S.graph - Z` incident to a vertex of
  `V_st \ (V(Q 0) ∪ V(Q (n - 1)))` has both ends in `V_st` and belongs to `E_st`.
* **Flatness (vortex-free disk rendition):** `R_st` is an ordinary (`≤ 3` terminals per cell) disk
  rendition of `(V_st, E_st)` on boundary `X' ++ Y'` (`Rendition.IsRenditionOn` + `IsOrdinary`). -/
structure DrawnIsolatedStrip (S : Society) (Z : Finset ℕ) (n : ℕ) (hn : 2 ≤ n) where
  rails : Fin n → Path
  X' : List ℕ
  Y' : List ℕ
  V_st : Set ℕ
  E_st : Set ℕ
  R_st : Rendition
  hX'_seg : Wall.IsSegmentList S.sites X'
  hY'_seg : Wall.IsSegmentList S.sites Y' ∨ Wall.IsSegmentList S.sites Y'.reverse
  hXY'_disj : Disjoint {v | v ∈ X'} {v | v ∈ Y'}
  hX'_nd : X'.Nodup
  hY'_nd : Y'.Nodup
  hX'_sub : (List.ofFn fun i : Fin n => (rails i).first).Sublist X'
  hY'_sub : (List.ofFn fun i : Fin n => (rails i).last).reverse.Sublist Y'
  hX'_ends : X'.head? = some (rails ⟨0, by omega⟩).first ∧
    X'.getLast? = some (rails ⟨n - 1, by omega⟩).first
  hY'_ends : Y'.head? = some (rails ⟨n - 1, by omega⟩).last ∧
    Y'.getLast? = some (rails ⟨0, by omega⟩).last
  hV_sub : V_st ⊆ {v | v < S.graph.n ∧ v ∉ Z}
  hE_sub : E_st ⊆ {j | ∃ h : j < S.graph.m,
    (S.graph.edge ⟨j, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z}
  hE_ends : ∀ j ∈ E_st, ∃ h : j < S.graph.m,
    (S.graph.edge ⟨j, h⟩).1 ∈ V_st ∧ (S.graph.edge ⟨j, h⟩).2 ∈ V_st
  hrails_V : ∀ i : Fin n, ∀ v ∈ (rails i).verts, v ∈ V_st
  hrails_E : ∀ i : Fin n, ∀ e ∈ (rails i).edges, e ∈ E_st
  hsites_in : ∀ v, v ∈ X' ∨ v ∈ Y' → v ∈ V_st
  hsites_only : ∀ v ∈ V_st, v ∈ S.sites → v ∈ X' ∨ v ∈ Y'
  /-- Isolation: every surviving edge of `S - Z` meeting
  `V_st \ V(rails 0 ∪ rails (n - 1))` lies inside `(V_st, E_st)`. -/
  hisolated : ∀ (j : Fin S.graph.m) (u v : ℕ),
    Joins (S.graph.edge j) u v → u ∉ Z → v ∉ Z →
    u ∈ V_st → u ∉ (rails ⟨0, by omega⟩).verts → u ∉ (rails ⟨n - 1, by omega⟩).verts →
    v ∈ V_st ∧ j.1 ∈ E_st
  hR_rend : R_st.IsRenditionOn S.graph V_st E_st (X' ++ Y')
  hR_ord : R_st.IsOrdinary

end

end MinorDecomp
