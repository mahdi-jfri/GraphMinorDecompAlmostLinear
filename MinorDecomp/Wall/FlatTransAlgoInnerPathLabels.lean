module

public import MinorDecomp.Wall.FlatTransAlgoPathLabelMeaning
public import MinorDecomp.Wall.FlatTransAlgoContactData
import MinorDecomp.Wram.FastArithHook

/-!
# The computed labels describe the inner transaction segments

The contact reader returns the inclusive contact bounds of `OrthTransData`
with one added to each upper bound. Hence labeling from its first to fourth
half-open bound labels exactly the path slice inside the outer cycle. The
transaction's disjointness ensures that its column labels remain distinct.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The path-label array computed from the outer cycle's contact records. -/
def OrthTransData.flatInnerPathLabels
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) : List ℕ :=
  flatLabelTransactionPrefix ⟨List.ofFn D.pO⟩ (List.replicate S.graph.n 0)
    (D.flatContactBounds ⟨0, hs⟩) w

/-- The path-label array has one entry per original graph vertex. -/
theorem OrthTransData.flatInnerPathLabels_length
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) :
    D.flatInnerPathLabels.length = S.graph.n :=
  (flatLabelTransactionPrefix_length ..).trans (List.length_replicate ..)

/-- Label `i + 1` occurs exactly on column `i`'s path slice inside the outer cycle. -/
theorem OrthTransData.flatInnerPathLabels_column
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) (v : ℕ)
    (hv : v < S.graph.n) :
    let r0 : Fin s := ⟨0, hs⟩
    D.flatInnerPathLabels.getD v 0 = i.1 + 1 ↔
      v ∈ (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
        (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2).verts := by
  intro r0
  let Q : Transaction := ⟨List.ofFn D.pO⟩
  let bounds := D.flatContactBounds r0
  have hbound : ∀ k (hk : k < Q.paths.length),
      (bounds k).2.2.2 ≤ (Q.paths[k]'hk).verts.length := by
    intro k hk
    have hkw : k < w := by simpa only [Q, List.length_ofFn] using hk
    have h := (D.flatTwoContacts_bounds ⟨k, hkw⟩ r0).2.2.2
    simpa only [bounds, OrthTransData.flatContactBounds, dite_eq_left hkw,
      Q, List.getElem_ofFn] using h
  have hdisj : ∀ j (hj : j < Q.paths.length) k (hk : k < Q.paths.length), j ≠ k →
      ∀ x ∈ (Q.paths[j]'hj).verts, x ∉ (Q.paths[k]'hk).verts := by
    intro j hj k hk hne x hx hy
    have hjw : j < w := by simpa only [Q, List.length_ofFn] using hj
    have hkw : k < w := by simpa only [Q, List.length_ofFn] using hk
    simp only [Q, List.getElem_ofFn] at hx hy
    exact Set.disjoint_left.mp (D.hpO_disj ⟨j, hjw⟩ ⟨k, hkw⟩
      (fun h => hne (congrArg Fin.val h))) hx hy
  have hi : i.1 < Q.paths.length := by simpa only [Q, List.length_ofFn] using i.2
  have hw : w = Q.paths.length := by simp only [Q, List.length_ofFn]
  have h := flatLabelTransactionPrefix_column Q S.graph.n bounds hbound hdisj hi hv w
    (Nat.le_of_eq hw)
  have hcontact : (bounds i.1).1 = D.xLo i r0 ∧
      (bounds i.1).2.2.2 = D.yHi i r0 + 1 := by
    simp [bounds, OrthTransData.flatContactBounds, i.2]
  change D.flatInnerPathLabels.getD v 0 = i.1 + 1 ↔ _ at h
  rw [h]
  simp only [i.2, true_and, hcontact.1, hcontact.2,
    List.getD_eq_getElem _ _ hi, Q, List.getElem_ofFn]
  rw [pathSlice_verts_mem]
  constructor
  · rintro ⟨t, ht, heq⟩
    have hord := D.hxy_ord i r0
    have hidx : D.xLo i r0 + t < (D.pO i).verts.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hidx] at heq
    exact ⟨D.xLo i r0 + t, by wr_omega, by wr_omega, hidx, heq⟩
  · rintro ⟨k, hlo, hhi, hk, heq⟩
    refine ⟨k - D.xLo i r0, by wr_omega, ?_⟩
    have he : D.xLo i r0 + (k - D.xLo i r0) = k := by wr_omega
    rw [he, List.getD_eq_getElem _ _ hk]
    exact heq

/-- The computed path labels use zero and the `w` column numbers only. -/
theorem OrthTransData.flatInnerPathLabels_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) {v : ℕ} (hv : v < S.graph.n) :
    D.flatInnerPathLabels.getD v 0 ≤ w :=
  flatLabelTransactionPrefix_le _ _ _ _ hv

end

end MinorDecomp.Wall
