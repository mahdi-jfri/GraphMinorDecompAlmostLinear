module

public import MinorDecomp.Wall.CrosscapFlatTransDisj
public import MinorDecomp.Wall.FlatTransAlgoColumnLabels
public import MinorDecomp.Wall.FlatTransAlgoOrient
public import MinorDecomp.Wall.FlatTransAlgoAlignRing
import MinorDecomp.Wram.FastArithHook

/-!
# Inner-Column Labels and Cycle-Alignment Bridge for Crosscap Transactions

This file provides the crosscap analogues of `FlatTransAlgoContactData`,
`FlatTransAlgoInnerPathLabels`, `FlatTransAlgoColumnLabels`, and the orientation/alignment
lemmas for `flatPrepareInnerLabels`.

The only geometric difference from the planar case is the arc-to-column map on `C 0`:
for `q : Fin (2 * w)`, `ccStripArcCol w q` maps `q < w` to `q` and `q ≥ w` to `q - w`
(instead of `2 * w - 1 - q`). Because `flatBuildColumnLabels` paints `(D.pO i)[xLo..yHi]`
with `i + 1` and carries the last non-zero label forward around the aligned cycle `C 0`, it
automatically assigns label `i + 1` to every vertex of `D.innerHVerts i` for crosscap
transactions as well.
-/

namespace MinorDecomp.Wall

/-! ## 1. Pure contact bounds, path labels, and inner-column labels for `CrosscapOrthTransData` -/

@[expose] public section

/-- The four half-open contact bounds of a `CrosscapOrthTransData` on cycle `r`. -/
def CrosscapOrthTransData.ccStripContactBounds
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (j : ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  if hj : j < w then
    (D.xLo ⟨j, hj⟩ r, D.xHi ⟨j, hj⟩ r + 1, D.yLo ⟨j, hj⟩ r, D.yHi ⟨j, hj⟩ r + 1)
  else (0, 0, 0, 0)

/-- The path-label array computed from the outer cycle's contact records for a crosscap family. -/
def CrosscapOrthTransData.ccStripInnerPathLabels
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) : List ℕ :=
  flatLabelTransactionPrefix ⟨List.ofFn D.pO⟩ (List.replicate S.graph.n 0)
    (D.ccStripContactBounds ⟨0, hs⟩) w

/-- The full original-vertex column label array produced by `flatBuildColumnLabels` for a
`CrosscapOrthTransData`. -/
def CrosscapOrthTransData.ccStripInnerColumnLabels
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) : List ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  flatRingLabelsPrefix ring D.ccStripInnerPathLabels D.ccStripInnerPathLabels ring.length

/-- The column index of an arc `q : Fin (2 * w)` on `C 0` in equal (crosscap) order:
`q` for `q < w`, and `q - w` for `q ≥ w`. -/
def ccStripArcCol (w : ℕ) (q : Fin (2 * w)) : Fin w :=
  if hq : q.1 < w then ⟨q.1, hq⟩ else ⟨q.1 - w, by wr_omega⟩

end

public section

theorem CrosscapOrthTransData.ccStripInnerPathLabels_length
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) :
    D.ccStripInnerPathLabels.length = S.graph.n :=
  (flatLabelTransactionPrefix_length ..).trans (List.length_replicate ..)

theorem CrosscapOrthTransData.ccStripInnerColumnLabels_length
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) :
    D.ccStripInnerColumnLabels.length = S.graph.n :=
  (flatRingLabelsPrefix_length ..).trans D.ccStripInnerPathLabels_length

theorem CrosscapOrthTransData.ccStripInnerPathLabels_column
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) (v : ℕ)
    (hv : v < S.graph.n) :
    let r0 : Fin s := ⟨0, hs⟩
    D.ccStripInnerPathLabels.getD v 0 = i.1 + 1 ↔
      v ∈ (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
        (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2).verts := by
  intro r0
  let Q : Transaction := ⟨List.ofFn D.pO⟩
  let bounds := D.ccStripContactBounds r0
  have hbound : ∀ k (hk : k < Q.paths.length),
      (bounds k).2.2.2 ≤ (Q.paths[k]'hk).verts.length := by
    intro k hk
    have hkw : k < w := by simpa only [Q, List.length_ofFn] using hk
    have h := (D.hxy_ord ⟨k, hkw⟩ r0).2.2.2.2
    simp only [bounds, CrosscapOrthTransData.ccStripContactBounds, dite_eq_left hkw, Q, List.getElem_ofFn]
    wr_omega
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
  have hcontact : (bounds i.1).1 = D.xLo i r0 ∧ (bounds i.1).2.2.2 = D.yHi i r0 + 1 := by
    simp [bounds, CrosscapOrthTransData.ccStripContactBounds, i.2]
  change D.ccStripInnerPathLabels.getD v 0 = i.1 + 1 ↔ _ at h
  rw [h]
  simp only [i.2, true_and, hcontact.1, hcontact.2, List.getD_eq_getElem _ _ hi, Q, List.getElem_ofFn]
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

theorem CrosscapOrthTransData.ccStripInnerPathLabels_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) {v : ℕ} (hv : v < S.graph.n) :
    D.ccStripInnerPathLabels.getD v 0 ≤ w :=
  flatLabelTransactionPrefix_le _ _ _ _ hv

private lemma ccStripInnerPathLabels_on_ring_contact
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (q : Fin (2 * w)) {t : ℕ}
    (ht1 : D.cLo ⟨0, hs⟩ q ≤ t) (ht2 : t ≤ D.cHi ⟨0, hs⟩ q)
    (ht : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length) :
    D.ccStripInnerPathLabels.getD
      (((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).getD t 0) 0 =
      (ccStripArcCol w q).1 + 1 := by
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hvC : ring[t]'ht ∈ (C r0).verts :=
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hvlt : ring[t]'ht < S.graph.n := (hN.grounded r0).1.2.2.2.2.1 _ hvC
  have hcol := D.ccStripInnerPathLabels_column (ccStripArcCol w q) _ hvlt
  dsimp only at hcol
  rw [List.getD_eq_getElem _ _ ht, hcol]
  unfold ccStripArcCol
  split_ifs with hq
  · obtain ⟨k, hk1, hk2, hklt, heq⟩ :=
      (D.hc_mem_X r0 ⟨q.1, hq⟩ (ring[t]'ht)).mpr ⟨t, ht1, ht2, ht, rfl⟩
    have ho := D.hxy_ord ⟨q.1, hq⟩ r0
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, hk1, by dsimp only [r0] at *; wr_omega, hklt, heq⟩
  · have hqeq : (⟨w + (q.1 - w), by wr_omega⟩ : Fin (2 * w)) = q :=
      Fin.ext (by dsimp only; wr_omega)
    obtain ⟨k, hk1, hk2, hklt, heq⟩ :=
      (D.hc_mem_Y r0 ⟨q.1 - w, by wr_omega⟩ (ring[t]'ht)).mpr
        ⟨t, hqeq.symm ▸ ht1, hqeq.symm ▸ ht2, ht, rfl⟩
    have ho := D.hxy_ord ⟨q.1 - w, by wr_omega⟩ r0
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, by dsimp only [r0] at *; wr_omega, hk2, hklt, heq⟩

private lemma ccStripInnerPathLabels_on_ring_gap
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (q : Fin (2 * w)) {t : ℕ}
    (ht1 : D.cHi ⟨0, hs⟩ q < t)
    (ht2 : t ≤ if h : q.1 + 1 < 2 * w then D.cLo ⟨0, hs⟩ ⟨q.1 + 1, h⟩ - 1
      else (D.ringCyc ⟨0, hs⟩).verts.length - 1)
    (ht : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length) :
    D.ccStripInnerPathLabels.getD
      (((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).getD t 0) 0 = 0 := by
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hnd : ring.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hvC : ring[t]'ht ∈ (C r0).verts :=
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hvlt : ring[t]'ht < S.graph.n := (hN.grounded r0).1.2.2.2.2.1 _ hvC
  rw [List.getD_eq_getElem _ _ ht]
  by_contra hne
  have hle := D.ccStripInnerPathLabels_le hvlt
  have hpos : 0 < D.ccStripInnerPathLabels.getD (ring[t]'ht) 0 := Nat.pos_of_ne_zero hne
  let i : Fin w := ⟨D.ccStripInnerPathLabels.getD (ring[t]'ht) 0 - 1, by wr_omega⟩
  have heq : D.ccStripInnerPathLabels.getD (ring[t]'ht) 0 = i.1 + 1 := by dsimp [i]; wr_omega
  have hmem := (D.ccStripInnerPathLabels_column i _ hvlt).mp heq
  rcases (pathSlice_verts_mem _ _ _).mp hmem with ⟨k, _, _, hk, hkeq⟩
  rcases (D.hxy_mem_C i r0 k hk).mp (hkeq ▸ hvC) with hX | hY
  · obtain ⟨t', ht'1, ht'2, ht'lt, ht'eq⟩ :=
      (D.hc_mem_X r0 i (ring[t]'ht)).mp ⟨k, hX.1, hX.2, hk, hkeq⟩
    have hteq : t' = t := (hnd.getElem_inj_iff).mp ht'eq
    subst hteq
    let q' : Fin (2 * w) := ⟨i.1, by wr_omega⟩
    rcases lt_trichotomy q' q with hlt | heq | hgt
    · have := D.hc_strict r0 hlt
      have := (D.hc_bounds r0 q).1
      dsimp only [r0, q'] at *; wr_omega
    · have hci : D.cHi r0 q' = D.cHi r0 q := congrArg (D.cHi r0) heq
      dsimp only [r0, q'] at *; wr_omega
    · have hgt_val : q.1 < q'.1 := hgt
      have hq1 : q.1 + 1 < 2 * w := by have := q'.2; wr_omega
      rw [dite_eq_left hq1] at ht2
      have hle' : D.cLo r0 ⟨q.1 + 1, hq1⟩ ≤ D.cLo r0 q' := by
        by_cases he : q.1 + 1 = q'.1
        · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext he; rw [this]
        · have := D.hc_strict r0 (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.lt_def.mpr (by dsimp only; wr_omega))
          have := (D.hc_bounds r0 ⟨q.1 + 1, hq1⟩).1; wr_omega
      have hpos' : 0 < D.cLo r0 ⟨q.1 + 1, hq1⟩ := by
        have := D.hc_strict r0 (show q < ⟨q.1 + 1, hq1⟩ from Fin.lt_def.mpr (by dsimp only; wr_omega)); wr_omega
      dsimp only [r0, q'] at *; wr_omega
  · obtain ⟨t', ht'1, ht'2, ht'lt, ht'eq⟩ :=
      (D.hc_mem_Y r0 i (ring[t]'ht)).mp ⟨k, hY.1, hY.2, hk, hkeq⟩
    have hteq : t' = t := (hnd.getElem_inj_iff).mp ht'eq
    subst hteq
    let q' : Fin (2 * w) := ⟨w + i.1, by wr_omega⟩
    rcases lt_trichotomy q' q with hlt | heq | hgt
    · have := D.hc_strict r0 hlt
      have := (D.hc_bounds r0 q).1
      dsimp only [r0, q'] at *; wr_omega
    · have hci : D.cHi r0 q' = D.cHi r0 q := congrArg (D.cHi r0) heq
      dsimp only [r0, q'] at *; wr_omega
    · have hgt_val : q.1 < q'.1 := hgt
      have hq1 : q.1 + 1 < 2 * w := by have := q'.2; wr_omega
      rw [dite_eq_left hq1] at ht2
      have hle' : D.cLo r0 ⟨q.1 + 1, hq1⟩ ≤ D.cLo r0 q' := by
        by_cases he : q.1 + 1 = q'.1
        · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext he; rw [this]
        · have := D.hc_strict r0 (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.lt_def.mpr (by dsimp only; wr_omega))
          have := (D.hc_bounds r0 ⟨q.1 + 1, hq1⟩).1; wr_omega
      have hpos' : 0 < D.cLo r0 ⟨q.1 + 1, hq1⟩ := by
        have := D.hc_strict r0 (show q < ⟨q.1 + 1, hq1⟩ from Fin.lt_def.mpr (by dsimp only; wr_omega)); wr_omega
      dsimp only [r0, q'] at *; wr_omega

/-- Every entry of `D.ccStripInnerColumnLabels` is `0` or a column label `1 .. w`. -/
theorem CrosscapOrthTransData.ccStripInnerColumnLabels_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) {v : ℕ} (hv : v < S.graph.n) :
    D.ccStripInnerColumnLabels.getD v 0 ≤ w := by
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hnd : ring.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  by_cases hmem : v ∈ ring
  · rcases List.mem_iff_getElem.mp hmem with ⟨t, ht, rfl⟩
    have hlen_ring : ring.length = (D.ringCyc r0).verts.length := List.length_rotate _ _
    let Sq : Finset (Fin (2 * w)) := Finset.univ.filter fun q => D.cLo r0 q ≤ t
    have hSq_ne : Sq.Nonempty := ⟨⟨0, by have := D.hw_pos; wr_omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D.hcLo_zero r0]; exact Nat.zero_le _⟩⟩
    let q := Sq.max' hSq_ne
    have hq_le : D.cLo r0 q ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Sq hSq_ne)).2
    have hq_hi : t ≤ if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1
        else (D.ringCyc r0).verts.length - 1 := by
      split_ifs with h
      · by_contra hgt
        have hle := Finset.le_max' Sq ⟨q.1 + 1, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by wr_omega⟩)
        have : q.1 + 1 ≤ q.1 := hle; wr_omega
      · wr_omega
    have hval := flatRingLabels_arc ring D.ccStripInnerPathLabels D.ccStripInnerPathLabels hnd
      (D.cLo r0 q) (t - D.cLo r0 q) ((ccStripArcCol w q).1 + 1) (by wr_omega)
      (ccStripInnerPathLabels_on_ring_contact D q le_rfl (D.hc_bounds r0 q).1
        (by rw [hlen_ring]; have := D.hc_bounds r0 q; wr_omega))
      (fun j hj => by
        have hidx : D.cLo r0 q + j + 1 < ring.length := by wr_omega
        by_cases hle : D.cLo r0 q + j + 1 ≤ D.cHi r0 q
        · right; exact ccStripInnerPathLabels_on_ring_contact D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx
        · left; exact ccStripInnerPathLabels_on_ring_gap D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx)
      (by wr_omega) (by rw [D.ccStripInnerPathLabels_length, Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht]; exact hv)
    rw [Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht] at hval
    change D.ccStripInnerColumnLabels.getD (ring[t]'ht) 0 = (ccStripArcCol w q).1 + 1 at hval
    rw [hval]
    exact (ccStripArcCol w q).2
  · unfold CrosscapOrthTransData.ccStripInnerColumnLabels
    rw [flatRingLabelsPrefix_getD_notMem _ _ _ hmem _ le_rfl]
    exact D.ccStripInnerPathLabels_le hv

/-- Label `i + 1` occurs in `D.ccStripInnerColumnLabels` at `v < S.graph.n` iff
`v ∈ D.innerHVerts i`. -/
theorem CrosscapOrthTransData.ccStripInnerColumnLabels_eq_iff
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) {v : ℕ}
    (hv : v < S.graph.n) :
    D.ccStripInnerColumnLabels.getD v 0 = i.1 + 1 ↔ v ∈ D.innerHVerts i := by
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hnd : ring.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  by_cases hmem : v ∈ ring
  · rcases List.mem_iff_getElem.mp hmem with ⟨t, ht, rfl⟩
    have hlen_ring : ring.length = (D.ringCyc r0).verts.length := List.length_rotate _ _
    let Sq : Finset (Fin (2 * w)) := Finset.univ.filter fun q => D.cLo r0 q ≤ t
    have hSq_ne : Sq.Nonempty := ⟨⟨0, by have := D.hw_pos; wr_omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D.hcLo_zero r0]; exact Nat.zero_le _⟩⟩
    let q := Sq.max' hSq_ne
    have hq_le : D.cLo r0 q ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Sq hSq_ne)).2
    have hq_hi : t ≤ if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1
        else (D.ringCyc r0).verts.length - 1 := by
      split_ifs with h
      · by_contra hgt
        have hle := Finset.le_max' Sq ⟨q.1 + 1, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by wr_omega⟩)
        have : q.1 + 1 ≤ q.1 := hle; wr_omega
      · wr_omega
    have hval := flatRingLabels_arc ring D.ccStripInnerPathLabels D.ccStripInnerPathLabels hnd
      (D.cLo r0 q) (t - D.cLo r0 q) ((ccStripArcCol w q).1 + 1) (by wr_omega)
      (ccStripInnerPathLabels_on_ring_contact D q le_rfl (D.hc_bounds r0 q).1
        (by rw [hlen_ring]; have := D.hc_bounds r0 q; wr_omega))
      (fun j hj => by
        have hidx : D.cLo r0 q + j + 1 < ring.length := by wr_omega
        by_cases hle : D.cLo r0 q + j + 1 ≤ D.cHi r0 q
        · right; exact ccStripInnerPathLabels_on_ring_contact D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx
        · left; exact ccStripInnerPathLabels_on_ring_gap D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx)
      (by wr_omega) (by rw [D.ccStripInnerPathLabels_length, Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht]; exact hv)
    rw [Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht] at hval
    change D.ccStripInnerColumnLabels.getD (ring[t]'ht) 0 = (ccStripArcCol w q).1 + 1 at hval
    have hv_arc : ring[t]'ht ∈ D.ring0Arc q := by
      unfold CrosscapOrthTransData.ring0Arc
      simp only [List.mem_ofFn]
      refine ⟨⟨t - D.cLo r0 q, by dsimp only [r0] at hq_le hq_hi ⊢; split_ifs at hq_hi ⊢ <;> wr_omega⟩, ?_⟩
      dsimp only [r0, ring] at hq_le ⊢
      simp only [Nat.add_sub_cancel' hq_le]
    have hv_col : ring[t]'ht ∈ D.innerHVerts (ccStripArcCol w q) := by
      unfold ccStripArcCol
      split_ifs with hq
      · exact Or.inr (Or.inl hv_arc)
      · refine Or.inr (Or.inr ?_)
        have hfeq : (⟨w + (q.1 - w), by wr_omega⟩ : Fin (2 * w)) = q :=
          Fin.ext (by dsimp only; wr_omega)
        simpa only [hfeq] using hv_arc
    rw [hval]
    constructor
    · intro h
      have heq : ccStripArcCol w q = i := Fin.ext (by wr_omega)
      exact heq ▸ hv_col
    · intro hi_mem
      by_contra hne
      have hne_col : ccStripArcCol w q ≠ i := fun h => hne (by rw [h])
      exact (cc_ft_innerHVerts_disj_col D (ccStripArcCol w q) i hne_col _ hv_col).2 hi_mem
  · unfold CrosscapOrthTransData.ccStripInnerColumnLabels
    have hcol := D.ccStripInnerPathLabels_column i v hv
    dsimp only at hcol
    rw [flatRingLabelsPrefix_getD_notMem _ _ _ hmem _ le_rfl, hcol]
    have hnot_arc : ∀ q : Fin (2 * w), v ∉ D.ring0Arc q := by
      intro q hq
      unfold CrosscapOrthTransData.ring0Arc at hq
      rcases List.mem_ofFn.mp hq with ⟨d, rfl⟩
      exact hmem (List.getElem_mem _)
    unfold CrosscapOrthTransData.innerHVerts
    simp only [Set.mem_ofPred_eq, hnot_arc, or_false]

/-! ## 2. Orientation, alignment, and `flatPrepareInnerLabels` specification for crosscap -/

private lemma ccPrep_path_first_mem {Q : Path} (h : Q.verts ≠ []) : Q.first ∈ Q.verts := by
  cases hv : Q.verts with
  | nil => exact (h hv).elim
  | cons _ _ => simp [Path.first, hv]

private lemma ccPrep_orientedPath_eq
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w)
    (marks : List ℕ) (hC : IsCrosscapWithSegments S P X Y)
    (hfirst : (P.paths[i.1]'(by have := D.hw; wr_omega)).first < marks.length)
    (hmarks : ∀ v < marks.length, marks.getD v 0 ≠ 0 ↔ v ∈ X) :
    flatOrientedPath (P.paths[i.1]'(by have := D.hw; wr_omega)) marks = D.pO i := by
  let Q := P.paths[i.1]'(by have := D.hw; wr_omega)
  have hne : Q.verts ≠ [] :=
    (hC.1.1 Q (List.getElem_mem (by have := D.hw; wr_omega))).1.1
  have hx : D.xs i ∈ X := D.hxs_sub.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hy : D.ys i ∈ Y := D.hys_sub.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rcases D.hpO_eq i with h | h
  · have hf' : Q.first = D.xs i := by
      have he := D.hpO_first i; rw [h] at he; exact he
    have hn : marks.getD Q.first 0 ≠ 0 := (hmarks _ hfirst).mpr (hf'.symm ▸ hx)
    change flatOrientedPath Q marks = D.pO i
    unfold flatOrientedPath
    split
    · contradiction
    · exact h.symm
  · have hf : Q.first = D.ys i := by
      have he := D.hpO_last i; rw [h, Path.reverse_last hne] at he; exact he
    have hz : marks.getD Q.first 0 = 0 := by
      by_contra hn
      have hXin := (hmarks _ hfirst).mp hn
      exact Set.disjoint_left.mp hC.2.2.2.2.1 hXin (hf.symm ▸ hy)
    change flatOrientedPath Q marks = D.pO i
    unfold flatOrientedPath
    split
    · exact h.symm
    · contradiction

lemma ccPrep_orient_tx_eq_pO
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hC : IsCrosscapWithSegments S P X Y)
    (marksX : List ℕ) (hlen : marksX.length = S.graph.n)
    (hmarksX : ∀ v < S.graph.n, marksX.getD v 0 ≠ 0 ↔ v ∈ X) :
    Transaction.encode ⟨P.paths.map (fun Q => flatOrientedPath Q marksX)⟩ =
      Transaction.encode ⟨List.ofFn D.pO⟩ := by
  congr 1; congr 1
  refine List.ext_getElem (by simp [D.hw]) fun i hi1 hi2 => ?_
  have hiw : i < w := by simpa only [List.length_ofFn] using hi2
  rw [List.getElem_map, List.getElem_ofFn]
  have hfirst : (P.paths[i]'(D.hw ▸ hiw)).first < marksX.length := by
    rw [hlen]
    have hQ := hC.1.1 (P.paths[i]'(D.hw ▸ hiw)) (List.getElem_mem _)
    exact hQ.1.2.2.2.1 _ (ccPrep_path_first_mem hQ.1.1)
  exact ccPrep_orientedPath_eq D ⟨i, hiw⟩ marksX hC hfirst (fun v hv => hmarksX v (hlen ▸ hv))

private lemma ccPrep_list_rotate_reverse (l : List ℕ) (d : ℕ) :
    (l.rotate d).reverse = l.reverse.rotate ((l.length - d % l.length) % l.length) := by
  by_cases hL : l.length = 0
  · cases l with | nil => rfl | cons _ _ => simp at hL
  · wr_set L := l.length
    have hLpos : 0 < L := by wr_omega
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_reverse, List.getElem_rotate, List.getElem_rotate, List.getElem_reverse]
    simp only [List.length_rotate, List.length_reverse]
    congr 1
    have hi : i < L := by simpa [L] using hi1
    have hm := Nat.mod_lt d hLpos
    have h1 : (L - 1 - i + d) % L = (L - 1 - i + d % L) % L := (Nat.add_mod_mod _ _ _).symm
    have h2 : (i + (L - d % L) % L) % L = (i + (L - d % L)) % L := Nat.add_mod_mod _ _ _
    change (L - 1 - i + d) % L = L - 1 - (i + (L - d % L) % L) % L
    rw [h1, h2]
    have hA : (L - 1 - i + d % L) % L =
        if L - 1 - i + d % L < L then L - 1 - i + d % L else L - 1 - i + d % L - L := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    have hB : (i + (L - d % L)) % L =
        if i + (L - d % L) < L then i + (L - d % L) else i + (L - d % L) - L := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    rw [hA, hB]
    split_ifs <;> wr_omega

lemma ccPrep_ring0_rot_or_rev_aligned
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (hw3 : 3 ≤ w) :
    let r0 : Fin s := ⟨0, hs⟩
    let target := (D.ringCyc r0).verts.rotate (D.rot r0)
    3 ≤ target.length ∧
    ∃ k : ℕ, (C r0).verts = target.rotate k ∨ (C r0).verts = target.reverse.rotate k := by
  intro r0 target
  have hL3 : 3 ≤ (D.ringCyc r0).verts.length := by
    have h01 := D.hc_strict r0 (show (⟨0, by wr_omega⟩ : Fin (2 * w)) < ⟨1, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
    have h12 := D.hc_strict r0 (show (⟨1, by wr_omega⟩ : Fin (2 * w)) < ⟨2, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
    have hb0 := D.hc_bounds r0 ⟨0, by wr_omega⟩
    have hb1 := D.hc_bounds r0 ⟨1, by wr_omega⟩
    have hb2 := D.hc_bounds r0 ⟨2, by wr_omega⟩
    wr_omega
  have htLen : target.length = (D.ringCyc r0).verts.length := List.length_rotate _ _
  refine ⟨by wr_omega, ?_⟩
  obtain ⟨k, hk | hk⟩ := cycle_verts_rot_or_rev (D.hringCyc_isCycle r0) (hN.grounded r0).1 hL3
    (D.hringCyc_verts r0) (D.hringCyc_edges r0)
  · wr_set L := (D.ringCyc r0).verts.length
    have hLpos : 0 < L := by wr_omega
    refine ⟨(k % L + (L - D.rot r0 % L)) % L, Or.inl ?_⟩
    rw [hk, List.rotate_rotate]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_rotate, List.getElem_rotate]
    congr 1
    have hmod : (D.rot r0 + (k % L + (L - D.rot r0 % L)) % L) % L = k % L := by
      have hm1 := Nat.mod_lt (D.rot r0) hLpos
      have hm2 := Nat.mod_lt k hLpos
      have h1 : (D.rot r0 + (k % L + (L - D.rot r0 % L)) % L) % L =
          (D.rot r0 % L + (k % L + (L - D.rot r0 % L))) % L := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod]
      have heq : D.rot r0 % L + (k % L + (L - D.rot r0 % L)) = k % L + L := by wr_omega
      rw [h1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hm2]
    change (i + k) % L = (i + (D.rot r0 + (k % L + (L - D.rot r0 % L)) % L)) % L
    rw [Nat.add_mod i (D.rot r0 + _), hmod, ← Nat.add_mod]
  · wr_set L := (D.ringCyc r0).verts.length
    have hLpos : 0 < L := by wr_omega
    wr_set d := (L - D.rot r0 % L) % L
    refine ⟨(k % L + (L - d % L)) % L, Or.inr ?_⟩
    rw [hk, show target.reverse = (D.ringCyc r0).verts.reverse.rotate d from
      ccPrep_list_rotate_reverse (D.ringCyc r0).verts (D.rot r0), List.rotate_rotate]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_rotate, List.getElem_rotate]
    simp only [List.length_reverse]
    congr 1
    have hmod : (d + (k % L + (L - d % L)) % L) % L = k % L := by
      have hm1 := Nat.mod_lt d hLpos
      have hm2 := Nat.mod_lt k hLpos
      have hd : d % L = d := Nat.mod_eq_of_lt (Nat.mod_lt _ hLpos)
      have h1 : (d + (k % L + (L - d % L)) % L) % L =
          (d % L + (k % L + (L - d % L))) % L := by
        rw [hd, Nat.add_mod_mod]
      have heq : d % L + (k % L + (L - d % L)) = k % L + L := by wr_omega
      rw [h1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hm2]
    change (i + k) % L = (i + (d + (k % L + (L - d % L)) % L)) % L
    rw [Nat.add_mod i (d + _), hmod, ← Nat.add_mod]

lemma ccPrep_align_ring0_witnesses
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (hw3 : 3 ≤ w) :
    let r0 : Fin s := ⟨0, hs⟩
    let target := (D.ringCyc r0).verts.rotate (D.rot r0)
    let Q0 := D.pO ⟨0, by wr_omega⟩
    let Q1 := D.pO ⟨1, by wr_omega⟩
    let Q2 := D.pO ⟨2, by wr_omega⟩
    let v0 := Q0.verts.getD (D.xLo ⟨0, by wr_omega⟩ r0) 0
    let v1 := Q1.verts.getD (D.xLo ⟨1, by wr_omega⟩ r0) 0
    let v2 := Q2.verts.getD (D.xLo ⟨2, by wr_omega⟩ r0) 0
    let x0Mark := flatLabelSlicePrefix Q0.verts (List.replicate S.graph.n 0)
      (D.xLo ⟨0, by wr_omega⟩ r0) 1 (D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0)
    target.Nodup ∧
    v0 ∈ target ∧ v1 ∈ target ∧ v2 ∈ target ∧
    target.idxOf v0 < target.idxOf v1 ∧ target.idxOf v1 < target.idxOf v2 ∧
    (∀ u ∈ target, u < x0Mark.length) ∧
    (∃ hi, hi + 1 < target.length ∧
      ∀ t (ht : t < target.length), x0Mark.getD (target[t]'ht) 0 ≠ 0 ↔ t ≤ hi) := by
  intro r0 target Q0 Q1 Q2 v0 v1 v2 x0Mark
  have hnd : target.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hlen_x0 : x0Mark.length = S.graph.n := by
    simp [x0Mark, flatLabelSlicePrefix_length]
  have hvit : ∀ (i : Fin w),
      ∃ t, D.cLo r0 ⟨i.1, by wr_omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨i.1, by wr_omega⟩ ∧
        ∃ ht : t < target.length, target[t]'ht = (D.pO i).verts.getD (D.xLo i r0) 0 := by
    intro i
    have hord := D.hxy_ord i r0
    have hget : (D.pO i).verts.getD (D.xLo i r0) 0 = (D.pO i).verts[D.xLo i r0]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    rw [hget]
    exact (D.hc_mem_X r0 i _).mp ⟨D.xLo i r0, le_rfl, hord.1, by wr_omega, rfl⟩
  obtain ⟨t0, ht0a, ht0b, ht0lt, ht0eq⟩ := hvit ⟨0, by wr_omega⟩
  obtain ⟨t1, ht1a, ht1b, ht1lt, ht1eq⟩ := hvit ⟨1, by wr_omega⟩
  obtain ⟨t2, ht2a, ht2b, ht2lt, ht2eq⟩ := hvit ⟨2, by wr_omega⟩
  dsimp only at ht0a ht0b ht1a ht1b ht2a ht2b
  have hidx_eq : ∀ {t} (ht : t < target.length), target.idxOf (target[t]'ht) = t := fun ht =>
    (hnd.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem ht)))
  have hv0_eq : v0 = target[t0]'ht0lt := ht0eq.symm
  have hv1_eq : v1 = target[t1]'ht1lt := ht1eq.symm
  have hv2_eq : v2 = target[t2]'ht2lt := ht2eq.symm
  have hi0 : target.idxOf v0 = t0 := by rw [hv0_eq]; exact hidx_eq ht0lt
  have hi1 : target.idxOf v1 = t1 := by rw [hv1_eq]; exact hidx_eq ht1lt
  have hi2 : target.idxOf v2 = t2 := by rw [hv2_eq]; exact hidx_eq ht2lt
  have h01 := D.hc_strict r0 (show (⟨0, by wr_omega⟩ : Fin (2 * w)) < ⟨1, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
  have h12 := D.hc_strict r0 (show (⟨1, by wr_omega⟩ : Fin (2 * w)) < ⟨2, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
  have hhi_lt : D.cHi r0 ⟨0, by wr_omega⟩ + 1 < target.length := by
    have := D.hc_bounds r0 ⟨1, by wr_omega⟩
    have : target.length = (D.ringCyc r0).verts.length := List.length_rotate _ _
    wr_omega
  refine ⟨hnd, hv0_eq ▸ List.getElem_mem ht0lt, hv1_eq ▸ List.getElem_mem ht1lt,
    hv2_eq ▸ List.getElem_mem ht2lt, by wr_omega, by wr_omega, ?_, D.cHi r0 ⟨0, by wr_omega⟩, hhi_lt, ?_⟩
  · intro u hu
    rw [hlen_x0]
    exact (hN.grounded r0).1.2.2.2.2.1 u ((D.hringCyc_verts r0 u).mp (List.mem_rotate.mp hu))
  · intro t ht
    have hu_lt : target[t]'ht < S.graph.n :=
      (hN.grounded r0).1.2.2.2.2.1 _ ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
    have hget := flatLabelSlicePrefix_getD Q0.verts (List.replicate S.graph.n 0)
      (D.xLo ⟨0, by wr_omega⟩ r0) 1 (D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0)
      (target[t]'ht) (by simp [hu_lt])
    change x0Mark.getD (target[t]'ht) 0 = _ at hget
    rw [hget]
    have hrep0 : (List.replicate S.graph.n 0).getD (target[t]'ht) 0 = 0 := by simp
    rw [hrep0]
    have hord0 := D.hxy_ord ⟨0, by wr_omega⟩ r0
    have hcond_iff : (∃ j < D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0,
        Q0.verts.getD (D.xLo ⟨0, by wr_omega⟩ r0 + j) 0 = target[t]'ht) ↔
        t ≤ D.cHi r0 ⟨0, by wr_omega⟩ := by
      have hXmem := D.hc_mem_X r0 ⟨0, by wr_omega⟩ (target[t]'ht)
      have hcLo0 : D.cLo r0 ⟨0, by wr_omega⟩ = 0 := D.hcLo_zero r0
      have hQ0len : Q0.verts.length = (D.pO ⟨0, by wr_omega⟩).verts.length := rfl
      constructor
      · rintro ⟨j, hj, hjeq⟩
        have hidx : D.xLo ⟨0, by wr_omega⟩ r0 + j < Q0.verts.length := by wr_omega
        rw [List.getD_eq_getElem _ _ hidx] at hjeq
        obtain ⟨t', ht'1, ht'2, ht'lt, ht'eq⟩ := hXmem.mp ⟨D.xLo ⟨0, by wr_omega⟩ r0 + j, by wr_omega, by wr_omega, hQ0len ▸ hidx, hjeq⟩
        dsimp only at ht'1 ht'2
        have hteq : t' = t := (hnd.getElem_inj_iff).mp ht'eq
        wr_omega
      · intro htle
        obtain ⟨k, hk1, hk2, hklt, hkeq⟩ := hXmem.mpr ⟨t, by dsimp only; wr_omega, by dsimp only; exact htle, ht, rfl⟩
        have hklt' : k < Q0.verts.length := hQ0len.symm ▸ hklt
        refine ⟨k - D.xLo ⟨0, by wr_omega⟩ r0, by wr_omega, ?_⟩
        have hidx : D.xLo ⟨0, by wr_omega⟩ r0 + (k - D.xLo ⟨0, by wr_omega⟩ r0) = k := by wr_omega
        rw [hidx, List.getD_eq_getElem _ _ hklt']; exact hkeq
    by_cases hc : ∃ j < D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0,
        Q0.verts.getD (D.xLo ⟨0, by wr_omega⟩ r0 + j) 0 = target[t]'ht
    · rw [ite_eq_left hc]; exact ⟨fun _ => hcond_iff.mp hc, fun _ => by wr_omega⟩
    · rw [ite_eq_right hc]; exact ⟨fun h => (h rfl).elim, fun h => (hc (hcond_iff.mpr h)).elim⟩


end

end MinorDecomp.Wall
