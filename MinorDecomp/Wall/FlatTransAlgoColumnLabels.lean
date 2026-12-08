module

public import MinorDecomp.Wall.FlatTransAlgoInnerPathLabels
public import MinorDecomp.Wall.FlatTransAlgoRingLabelMeaning
public import MinorDecomp.Wall.FlatTransAlgoInnerColumns
import MinorDecomp.Wram.FastArithHook

/-!
# Full inner-column labels for GSW Lemma 7.1

This file proves that the vertex label array built by `flatBuildColumnLabels` on the oriented
transaction and the aligned outer cycle `C 0` assigns label `i + 1` to every vertex of
`D.innerHVerts i` (`i : Fin w`) and label `0` to all other vertices of `S.graph`.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The full original-vertex column label array produced by `flatBuildColumnLabels` from
`D.flatInnerPathLabels` and the aligned outer cycle `(D.ringCyc r0).verts.rotate (D.rot r0)`. -/
def OrthTransData.flatInnerColumnLabels
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) : List ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  flatRingLabelsPrefix ring D.flatInnerPathLabels D.flatInnerPathLabels ring.length

/-- The full column label array has one entry per original graph vertex. -/
theorem OrthTransData.flatInnerColumnLabels_length
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) :
    D.flatInnerColumnLabels.length = S.graph.n :=
  (flatRingLabelsPrefix_length ..).trans D.flatInnerPathLabels_length

/-- Writing cycle labels leaves entries outside `ring` unchanged. -/
theorem flatRingLabelsPrefix_getD_notMem (ring labels initial : List ℕ)
    {v : ℕ} (hv : v ∉ ring) :
    ∀ k, k ≤ ring.length →
      (flatRingLabelsPrefix ring labels initial k).getD v 0 = initial.getD v 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hklt : k < ring.length := by wr_omega
    have hneq : ring.getD k 0 ≠ v := by
      intro h
      apply hv
      rw [← h, List.getD_eq_getElem _ _ hklt]
      exact List.getElem_mem hklt
    have hlen := flatRingLabelsPrefix_length ring labels initial k
    by_cases hvlt : v < initial.length
    · rw [flatRingLabelsPrefix, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hvlt),
        List.getElem_set_ne hneq, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ih (by wr_omega)
    · rw [flatRingLabelsPrefix, List.getD_eq_default _ _ (by rw [List.length_set, hlen]; wr_omega),
        List.getD_eq_default _ _ (by wr_omega)]

/-- The column label of an arc index `q : Fin (2 * w)` is `q.1 + 1` for `q < w` and
`(2 * w - 1 - q.1) + 1` for `q ≥ w`. -/
def flatArcCol (w : ℕ) (q : Fin (2 * w)) : Fin w :=
  if hq : q.1 < w then ⟨q.1, hq⟩ else ⟨2 * w - 1 - q.1, by wr_omega⟩

private lemma flatInnerPathLabels_on_ring_contact
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (q : Fin (2 * w)) {t : ℕ}
    (ht1 : D.cLo ⟨0, hs⟩ q ≤ t) (ht2 : t ≤ D.cHi ⟨0, hs⟩ q)
    (ht : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length) :
    D.flatInnerPathLabels.getD
      (((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).getD t 0) 0 =
      (flatArcCol w q).1 + 1 := by
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hvC : ring[t]'ht ∈ (C r0).verts :=
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hvlt : ring[t]'ht < S.graph.n := (hN.grounded r0).1.2.2.2.2.1 _ hvC
  have hcol := D.flatInnerPathLabels_column (flatArcCol w q) _ hvlt
  dsimp only at hcol
  rw [List.getD_eq_getElem _ _ ht, hcol]
  unfold flatArcCol
  split_ifs with hq
  · obtain ⟨k, hk1, hk2, hklt, heq⟩ :=
      (D.hc_mem_X r0 ⟨q.1, hq⟩ (ring[t]'ht)).mpr ⟨t, ht1, ht2, ht, rfl⟩
    have ho := D.hxy_ord ⟨q.1, hq⟩ r0
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, hk1, by dsimp only [r0] at *; wr_omega, hklt, heq⟩
  · have hqeq : (⟨2 * w - 1 - (2 * w - 1 - q.1), by wr_omega⟩ : Fin (2 * w)) = q :=
      Fin.ext (by dsimp only; wr_omega)
    obtain ⟨k, hk1, hk2, hklt, heq⟩ :=
      (D.hc_mem_Y r0 ⟨2 * w - 1 - q.1, by wr_omega⟩ (ring[t]'ht)).mpr
        ⟨t, hqeq.symm ▸ ht1, hqeq.symm ▸ ht2, ht, rfl⟩
    have ho := D.hxy_ord ⟨2 * w - 1 - q.1, by wr_omega⟩ r0
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, by dsimp only [r0] at *; wr_omega, hk2, hklt, heq⟩

private lemma flatInnerPathLabels_on_ring_gap
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (q : Fin (2 * w)) {t : ℕ}
    (ht1 : D.cHi ⟨0, hs⟩ q < t)
    (ht2 : t ≤ if h : q.1 + 1 < 2 * w then D.cLo ⟨0, hs⟩ ⟨q.1 + 1, h⟩ - 1
      else (D.ringCyc ⟨0, hs⟩).verts.length - 1)
    (ht : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length) :
    D.flatInnerPathLabels.getD
      (((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).getD t 0) 0 = 0 := by
  let r0 : Fin s := ⟨0, hs⟩
  let ring := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hnd : ring.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hvC : ring[t]'ht ∈ (C r0).verts :=
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hvlt : ring[t]'ht < S.graph.n := (hN.grounded r0).1.2.2.2.2.1 _ hvC
  rw [List.getD_eq_getElem _ _ ht]
  by_contra hne
  have hle := D.flatInnerPathLabels_le hvlt
  have hpos : 0 < D.flatInnerPathLabels.getD (ring[t]'ht) 0 := Nat.pos_of_ne_zero hne
  let i : Fin w := ⟨D.flatInnerPathLabels.getD (ring[t]'ht) 0 - 1, by wr_omega⟩
  have heq : D.flatInnerPathLabels.getD (ring[t]'ht) 0 = i.1 + 1 := by dsimp [i]; wr_omega
  have hmem := (D.flatInnerPathLabels_column i _ hvlt).mp heq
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
          have := (D.hc_bounds r0 ⟨q.1 + 1, hq1⟩).1
          wr_omega
      have hpos' : 0 < D.cLo r0 ⟨q.1 + 1, hq1⟩ := by
        have := D.hc_strict r0 (show q < ⟨q.1 + 1, hq1⟩ from Fin.lt_def.mpr (by dsimp only; wr_omega)); wr_omega
      dsimp only [r0, q'] at *; wr_omega
  · obtain ⟨t', ht'1, ht'2, ht'lt, ht'eq⟩ :=
      (D.hc_mem_Y r0 i (ring[t]'ht)).mp ⟨k, hY.1, hY.2, hk, hkeq⟩
    have hteq : t' = t := (hnd.getElem_inj_iff).mp ht'eq
    subst hteq
    let q' : Fin (2 * w) := ⟨2 * w - 1 - i.1, by wr_omega⟩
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
          have := (D.hc_bounds r0 ⟨q.1 + 1, hq1⟩).1
          wr_omega
      have hpos' : 0 < D.cLo r0 ⟨q.1 + 1, hq1⟩ := by
        have := D.hc_strict r0 (show q < ⟨q.1 + 1, hq1⟩ from Fin.lt_def.mpr (by dsimp only; wr_omega)); wr_omega
      dsimp only [r0, q'] at *; wr_omega

/-- Every entry of `D.flatInnerColumnLabels` is `0` or a column label `1 .. w`. -/
theorem OrthTransData.flatInnerColumnLabels_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) {v : ℕ} (hv : v < S.graph.n) :
    D.flatInnerColumnLabels.getD v 0 ≤ w := by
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
    have hval := flatRingLabels_arc ring D.flatInnerPathLabels D.flatInnerPathLabels hnd
      (D.cLo r0 q) (t - D.cLo r0 q) ((flatArcCol w q).1 + 1) (by wr_omega)
      (flatInnerPathLabels_on_ring_contact D q le_rfl (D.hc_bounds r0 q).1
        (by rw [hlen_ring]; have := D.hc_bounds r0 q; wr_omega))
      (fun j hj => by
        have hidx : D.cLo r0 q + j + 1 < ring.length := by wr_omega
        by_cases hle : D.cLo r0 q + j + 1 ≤ D.cHi r0 q
        · right
          exact flatInnerPathLabels_on_ring_contact D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx
        · left
          exact flatInnerPathLabels_on_ring_gap D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx)
      (by wr_omega) (by rw [D.flatInnerPathLabels_length, Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht]; exact hv)
    rw [Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht] at hval
    change D.flatInnerColumnLabels.getD (ring[t]'ht) 0 = (flatArcCol w q).1 + 1 at hval
    rw [hval]
    exact (flatArcCol w q).2
  · unfold OrthTransData.flatInnerColumnLabels
    rw [flatRingLabelsPrefix_getD_notMem _ _ _ hmem _ le_rfl]
    exact D.flatInnerPathLabels_le hv

/-- Label `i + 1` occurs in `D.flatInnerColumnLabels` at `v < S.graph.n` iff `v ∈ D.innerHVerts i`. -/
theorem OrthTransData.flatInnerColumnLabels_eq_iff
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) {v : ℕ}
    (hv : v < S.graph.n) :
    D.flatInnerColumnLabels.getD v 0 = i.1 + 1 ↔ v ∈ D.innerHVerts i := by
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
    have hval := flatRingLabels_arc ring D.flatInnerPathLabels D.flatInnerPathLabels hnd
      (D.cLo r0 q) (t - D.cLo r0 q) ((flatArcCol w q).1 + 1) (by wr_omega)
      (flatInnerPathLabels_on_ring_contact D q le_rfl (D.hc_bounds r0 q).1
        (by rw [hlen_ring]; have := D.hc_bounds r0 q; wr_omega))
      (fun j hj => by
        have hidx : D.cLo r0 q + j + 1 < ring.length := by wr_omega
        by_cases hle : D.cLo r0 q + j + 1 ≤ D.cHi r0 q
        · right
          exact flatInnerPathLabels_on_ring_contact D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx
        · left
          exact flatInnerPathLabels_on_ring_gap D q (by dsimp only [r0] at *; wr_omega)
            (by dsimp only [r0] at *; wr_omega) hidx)
      (by wr_omega) (by rw [D.flatInnerPathLabels_length, Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht]; exact hv)
    rw [Nat.add_sub_cancel' hq_le, List.getD_eq_getElem _ _ ht] at hval
    change D.flatInnerColumnLabels.getD (ring[t]'ht) 0 = (flatArcCol w q).1 + 1 at hval
    have hv_arc : ring[t]'ht ∈ D.ring0Arc q := by
      unfold OrthTransData.ring0Arc
      simp only [List.mem_ofFn]
      refine ⟨⟨t - D.cLo r0 q, by dsimp only [r0] at hq_le hq_hi ⊢; split_ifs at hq_hi ⊢ <;> wr_omega⟩, ?_⟩
      dsimp only [r0, ring] at hq_le ⊢
      simp only [Nat.add_sub_cancel' hq_le]
    have hv_col : ring[t]'ht ∈ D.innerHVerts (flatArcCol w q) := by
      unfold flatArcCol
      split_ifs with hq
      · exact Or.inr (Or.inl hv_arc)
      · refine Or.inr (Or.inr ?_)
        have hfeq : (⟨2 * w - 1 - (2 * w - 1 - q.1), by wr_omega⟩ : Fin (2 * w)) = q :=
          Fin.ext (by dsimp only; wr_omega)
        simpa only [hfeq] using hv_arc
    rw [hval]
    constructor
    · intro h
      have heq : flatArcCol w q = i := Fin.ext (by wr_omega)
      exact heq ▸ hv_col
    · intro hi_mem
      by_contra hne
      have hne_col : flatArcCol w q ≠ i := fun h => hne (by rw [h])
      exact (ft_innerHVerts_disj_col D (flatArcCol w q) i hne_col _ hv_col).2 hi_mem
  · unfold OrthTransData.flatInnerColumnLabels
    have hcol := D.flatInnerPathLabels_column i v hv
    dsimp only at hcol
    rw [flatRingLabelsPrefix_getD_notMem _ _ _ hmem _ le_rfl, hcol]
    have hnot_arc : ∀ q : Fin (2 * w), v ∉ D.ring0Arc q := by
      intro q hq
      unfold OrthTransData.ring0Arc at hq
      rcases List.mem_ofFn.mp hq with ⟨d, rfl⟩
      exact hmem (List.getElem_mem _)
    unfold OrthTransData.innerHVerts
    simp only [Set.mem_ofPred_eq, hnot_arc, or_false]

end

end MinorDecomp.Wall
