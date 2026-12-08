module

public import MinorDecomp.Wall.FlatTransAlgoTwoContacts
public import MinorDecomp.Wall.OrthTrans
public import MinorDecomp.Wall.FlatTransAlgoOrient
public import MinorDecomp.Wall.FlatTransAlgoTransactionContacts
import MinorDecomp.Wram.FastArithHook

/-!
# Matching the scanned contacts to the orthogonal transaction data

The first step of `find_flat_transaction` (GSW Lemma 7.1,
arXiv:2504.02532v1) builds `OrthTransData`. Its four contact bounds for a path
and cycle satisfy the exact input description of the two-contact reader.
This file proves that match, using the two connected contacts and the middle
vertex separating them. It does not assume the bounds are machine inputs.
-/

namespace MinorDecomp.Wall

public section

/-- The contact reader's half-open bounds are the inclusive bounds of
`OrthTransData`, with one added to each upper endpoint. -/
theorem OrthTransData.flatTwoContacts_bounds {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) (r : Fin s) :
    D.xLo i r < D.xHi i r + 1 ∧ D.xHi i r + 1 < D.yLo i r ∧
      D.yLo i r < D.yHi i r + 1 ∧ D.yHi i r + 1 ≤ (D.pO i).verts.length := by
  have h := D.hxy_ord i r
  wr_omega

/-- Testing the first boundary computes the same orientation as `OrthTransData.build`.
The mark-array conditions are exactly those needed by `flatOrientPathSpec`. -/
theorem OrthTransData.flatOrientedPath_eq {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w)
    (marks : List ℕ) (hplanar : IsPlanarWithSegments S P X Y)
    (hfirst : (P.paths[i.1]'(by have := D.hw; wr_omega)).first < marks.length)
    (hmarks : ∀ v < marks.length, marks.getD v 0 ≠ 0 ↔ v ∈ X) :
    flatOrientedPath (P.paths[i.1]'(by have := D.hw; wr_omega)) marks = D.pO i := by
  let Q := P.paths[i.1]'(by have := D.hw; wr_omega)
  have hne : Q.verts ≠ [] :=
    (hplanar.1.1 Q (List.getElem_mem (by have := D.hw; wr_omega))).1.1
  have hx : D.xs i ∈ X := D.hxs_sub.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hy : D.ys i ∈ Y := D.hys_sub.subset
    (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
  rcases D.hpO_eq i with h | h
  · have hf' : Q.first = D.xs i := by
      have he := D.hpO_first i
      rw [h] at he
      exact he
    have hn : marks.getD Q.first 0 ≠ 0 := (hmarks _ hfirst).mpr (hf'.symm ▸ hx)
    change flatOrientedPath Q marks = D.pO i
    unfold flatOrientedPath
    split
    · contradiction
    · exact h.symm
  · have hf : Q.first = D.ys i := by
      have he := D.hpO_last i
      rw [h, Path.reverse_last hne] at he
      exact he
    have hz : marks.getD Q.first 0 = 0 := by
      by_contra hn
      have hXin := (hmarks _ hfirst).mp hn
      exact Set.disjoint_left.mp hplanar.2.2.2.2.1 hXin (hf.symm ▸ hy)
    change flatOrientedPath Q marks = D.pO i
    unfold flatOrientedPath
    split
    · exact h.symm
    · contradiction

/-- The four half-open contact bounds in the output-table format. Values beyond
this transaction's column range are unused by the contact pass. -/
@[expose] def OrthTransData.flatContactBounds {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (j : ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  if hj : j < w then
    (D.xLo ⟨j, hj⟩ r, D.xHi ⟨j, hj⟩ r + 1, D.yLo ⟨j, hj⟩ r, D.yHi ⟨j, hj⟩ r + 1)
  else (0, 0, 0, 0)

end

end MinorDecomp.Wall
