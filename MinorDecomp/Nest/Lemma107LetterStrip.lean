module

public import MinorDecomp.Nest.Lemma107LetterHyp
public import MinorDecomp.Nest.CropFamily
import all MinorDecomp.Nest.CropFamily
import MinorDecomp.Wram.FastArithHook

/-!
# The strip of a crosscap family

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws a crosscap from one family
whose ends on the two boundaries come in the same order. Lemma 10.6 gives an isolated
strip of that family with a disk rendition on the boundary `X ++ Y.reverse`
(`Wall.Lemma106CrosscapStatement`). The converter `drawnIsolatedStrip_of_wall` turns a planar
strip into a `DrawnIsolatedStrip`, the form that the rest of Lemma 10.7 uses.

The strip does not see the cyclic order of the society. It sees the graph, the set of society
vertices, and the two boundaries. So we reorder the society vertices: we put `X`, then `Y` reversed,
then the other society vertices (`letterFlipSites`). In this order the crosscap family is planar,
with boundaries `X` and `Y.reverse`, and its strip is the same subgraph. The converter applies. The
segments it returns are runs of the reordered society vertices inside `X` or inside `Y.reverse`, so
they are runs of `X` or `Y`, hence segments of the true order too.

* `letterDrawnStrip_of_crosscap`: the converter for a crosscap strip.
* `letter_crosscap_strip`: Lemma 10.6 for one crosscap family, in the form of
  `wall_lemma_10_6_single_strip` (no guards, since a letter has none).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Runs of a cyclic order -/

/-- A segment of `A ++ B` that lies in `A` is a run of `A`, when `B` is not empty and the list has
no repeats: a run inside `A` cannot pass the first entry of `B`. -/
theorem letterSeg_infix_block {A B W : List ℕ} (hnd : (A ++ B).Nodup) (hB : B ≠ [])
    (hW : Wall.IsSegmentList (A ++ B) W) (hWne : W ≠ []) (hWA : ∀ v ∈ W, v ∈ A) :
    W <:+: A := by
  obtain ⟨r, hr⟩ := hW
  have hdisj := List.disjoint_of_nodup_append hnd
  have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
  have hN : 0 < (A ++ B).length := by simp only [List.length_append]; omega
  have hWpos : 0 < W.length := List.length_pos_of_ne_nil hWne
  set r' := r % (A ++ B).length with hr'_def
  have hr'lt : r' < (A ++ B).length := Nat.mod_lt _ hN
  have hpre : W <+: (A ++ B).rotate r' := by rw [hr'_def, List.rotate_mod]; exact hr
  -- The first vertex of `W` sits at position `r'`, which lies in `A`.
  have hrA : r' < A.length := by
    by_contra hge
    have h0 := hpre.getElem hWpos
    rw [List.getElem_rotate] at h0
    have hidx : (0 + r') % (A ++ B).length = r' := by rw [Nat.zero_add, Nat.mod_eq_of_lt hr'lt]
    have hmemB : W[0] ∈ B := by
      rw [h0]; simp only [hidx]
      rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
    exact hdisj (hWA _ (List.getElem_mem hWpos)) hmemB
  have hrot : (A ++ B).rotate r' = A.drop r' ++ (B ++ (A ++ B).take r') := by
    rw [List.rotate_eq_drop_append_take (by omega), List.drop_append_of_le_length (by omega),
      List.append_assoc]
  rw [hrot] at hpre
  -- `W` stops before the first vertex of `B`.
  have hlen : W.length ≤ (A.drop r').length := by
    by_contra hgt
    have hk : (A.drop r').length < W.length := by omega
    have hk' := hpre.getElem hk
    rw [List.getElem_append_right (le_refl _)] at hk'
    have hmemB : W[(A.drop r').length] ∈ B := by
      rw [hk']; simp only [Nat.sub_self]
      rw [List.getElem_append_left hBpos]; exact List.getElem_mem _
    exact hdisj (hWA _ (List.getElem_mem hk)) hmemB
  have hWd : W <+: A.drop r' :=
    List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) hlen
  exact List.infix_iff_prefix_suffix.mpr ⟨_, hWd, List.drop_suffix _ _⟩

/-- A run of a segment is a segment. -/
theorem letterSeg_of_infix {L X W : List ℕ} (hX : Wall.IsSegmentList L X) (hW : W <:+: X) :
    Wall.IsSegmentList L W := by
  obtain ⟨k, u, hu⟩ := hX
  obtain ⟨s, t, rfl⟩ := hW
  have hs : s.length ≤ (L.rotate k).length := by
    have := congrArg List.length hu
    simp only [List.length_append] at this
    omega
  refine ⟨k + s.length, ?_⟩
  rw [← List.rotate_rotate, List.rotate_eq_drop_append_take hs, ← hu]
  simp only [List.append_assoc, List.drop_left']
  exact List.prefix_append _ _

/-- A segment of a list is a segment of each of its rotations. -/
theorem letterSeg_rotate {L W : List ℕ} (hW : Wall.IsSegmentList L W) (k : ℕ) :
    Wall.IsSegmentList (L.rotate k) W := by
  obtain ⟨r, hr⟩ := hW
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · have hL : L = [] := List.eq_nil_of_length_eq_zero h0
    subst hL
    exact ⟨0, by simpa using hr⟩
  · have hk : k ≤ L.length * k := Nat.le_mul_of_pos_left k hpos
    refine ⟨r + L.length * k - k, ?_⟩
    rw [List.rotate_rotate, show k + (r + L.length * k - k) = L.length * k + r by omega,
      ← List.rotate_rotate, List.rotate_length_mul]
    exact hr

/-! ## The reordered society vertices -/

/-- The society vertices `Ω` reordered as `X`, then `Y` reversed, then the other society vertices in
their order. In this order a crosscap family with boundaries `X` and `Y` is planar with boundaries
`X` and `Y.reverse`. -/
def letterFlipSites (Ω X Y : List ℕ) : List ℕ :=
  X ++ (Y.reverse ++ Ω.filter fun v => decide (v ∉ X ∧ v ∉ Y))

/-- The society `S` with its society vertices reordered by `letterFlipSites`. -/
def letterFlipSociety (S : Society) (X Y : List ℕ) : Society :=
  ⟨S.graph, letterFlipSites S.sites X Y⟩

theorem letterFlipSites_mem {Ω X Y : List ℕ} (hX : ∀ v ∈ X, v ∈ Ω) (hY : ∀ v ∈ Y, v ∈ Ω)
    (v : ℕ) : v ∈ letterFlipSites Ω X Y ↔ v ∈ Ω := by
  unfold letterFlipSites
  simp only [List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | h | ⟨h, -⟩)
    · exact hX v h
    · exact hY v h
    · exact h
  · intro h
    by_cases hx : v ∈ X
    · exact Or.inl hx
    · by_cases hy : v ∈ Y
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr ⟨h, hx, hy⟩)

theorem letterFlipSites_nodup {Ω X Y : List ℕ} (hΩ : Ω.Nodup) (hXn : X.Nodup) (hYn : Y.Nodup)
    (hXY : Disjoint {v | v ∈ X} {v | v ∈ Y}) : (letterFlipSites Ω X Y).Nodup := by
  unfold letterFlipSites
  rw [List.nodup_append, List.nodup_append]
  refine ⟨hXn, ⟨List.nodup_reverse.mpr hYn, hΩ.filter _, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2.2 (List.mem_reverse.mp ha)
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact Set.disjoint_left.mp hXY ha hb
    · exact hb ha

/-! ## The strip only sees the set of society vertices -/

/-- The strip subgraph depends on the society only through its graph and its set of society
vertices, and on the boundaries only through their sets. -/
theorem letter_stripSubgraph_congr {S S' : Society} (hG : S'.graph = S.graph)
    (hmem : ∀ v, v ∈ S'.sites ↔ v ∈ S.sites) (Q : Transaction) {X Y X' Y' : List ℕ}
    (hX : ∀ v, v ∈ X' ↔ v ∈ X) (hY : ∀ v, v ∈ Y' ↔ v ∈ Y) :
    Wall.stripSubgraph S' Q X' Y' = Wall.stripSubgraph S Q X Y := by
  obtain ⟨G', s'⟩ := S'
  obtain ⟨G, s⟩ := S
  simp only at hG hmem
  subst hG
  have hH : Wall.stripBaseH ⟨G', s'⟩ Q = Wall.stripBaseH ⟨G', s⟩ Q := by
    unfold Wall.stripBaseH
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmem]
  have hH' : Wall.stripBaseH' Q X' Y' = Wall.stripBaseH' Q X Y := by
    unfold Wall.stripBaseH'
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, hX, hY]
  unfold Wall.stripSubgraph Wall.IsStripBridge Wall.stripInnerCore
  rw [hH, hH']

/-- The strip society depends on the society only through its graph and its strip subgraph. -/
theorem letter_stripSociety_congr {S S' : Society} (hG : S'.graph = S.graph) (Q : Transaction)
    {X Y : List ℕ} (h : Wall.stripSubgraph S' Q X Y = Wall.stripSubgraph S Q X Y) :
    Wall.stripSociety S' Q X Y = Wall.stripSociety S Q X Y := by
  obtain ⟨G', s'⟩ := S'
  obtain ⟨G, s⟩ := S
  simp only at hG
  subst hG
  unfold Wall.stripSociety
  rw [h]

/-! ## The converter -/

/-- An isolated flat crosscap strip in `S - Z` (from `Wall.Lemma106CrosscapStatement`) gives a
`DrawnIsolatedStrip S Z n hn`. Its paths run from `X'` to `Y'`. Here `X'` is a run of `X` and `Y'`
a run of `Y.reverse`, so the disk rendition of the strip is on `X' ++ Y'`, part of the boundary
`X ++ Y.reverse` of Lemma 10.6.

The proof reorders the society vertices by `letterFlipSites`. Then the family is planar with
boundaries `X` and `Y.reverse`, its strip is unchanged, and `drawnIsolatedStrip_of_wall` applies. -/
theorem letterDrawnStrip_of_crosscap {S : Society} (hS : S.IsValid) (Z : Finset ℕ)
    (hZ : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites)
    {n : ℕ} (hn : 2 ≤ n) {Q : Transaction} {X Y : List ℕ}
    (hQlen : Q.paths.length = n)
    (hCr : Wall.IsCrosscapWithSegments (Wall.deleteVertsSociety S Z) Q X Y)
    (hIso : Wall.IsIsolatedTransaction (Wall.deleteVertsSociety S Z) Q X Y)
    (hFlat : Wall.IsFlatTransaction (Wall.deleteVertsSociety S Z) Q X Y.reverse) :
    ∃ st : DrawnIsolatedStrip S Z n hn,
      (∀ i : Fin n,
        (st.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n,
        (st.rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts ∨
        (st.rails i).verts = (Q.paths[i.1]'(hQlen.symm ▸ i.2)).verts.reverse) ∧
      st.X'.Sublist X ∧ st.Y'.Sublist Y.reverse ∧
      st.V_st ⊆ (Wall.stripSubgraph (Wall.deleteVertsSociety S Z) Q X Y).verts := by
  obtain ⟨hTx, hlen, hsegX, hsegY, hXY, -, xs, ys, hxs, hys, hends, hxsX, hysY⟩ := hCr
  -- The society vertices of `S - Z` are the society vertices of `S`.
  change Wall.IsSegmentList S.sites X at hsegX
  change Wall.IsSegmentList S.sites Y at hsegY
  have hXsub : ∀ v ∈ X, v ∈ S.sites := Wall.isSegmentList_subset hsegX
  have hYsub : ∀ v ∈ Y, v ∈ S.sites := Wall.isSegmentList_subset hsegY
  have hXn : X.Nodup := Wall.isSegmentList_nodup hS.2.1 hsegX
  have hYn : Y.Nodup := Wall.isSegmentList_nodup hS.2.1 hsegY
  have hXne : X ≠ [] := by
    intro h; subst h
    have := hxsX.length_le; simp only [List.length_nil] at this; omega
  have hYne : Y ≠ [] := by
    intro h; subst h
    have := hysY.length_le; simp only [List.length_nil] at this; omega
  have hmem := letterFlipSites_mem hXsub hYsub
  let S' : Society := letterFlipSociety S X Y
  have hS' : S'.IsValid :=
    ⟨hS.1, letterFlipSites_nodup hS.2.1 hXn hYn hXY, fun v hv => hS.2.2 v ((hmem v).1 hv)⟩
  have hZ' : ∀ z ∈ Z, z < S'.graph.n ∧ z ∉ S'.sites :=
    fun z hz => ⟨(hZ z hz).1, fun h => (hZ z hz).2 ((hmem z).1 h)⟩
  -- The boundaries `X` and `Y.reverse` are segments of the new order.
  have hsegX' : Wall.IsSegmentList S'.sites X := ⟨0, by
    rw [List.rotate_zero]; exact List.prefix_append _ _⟩
  have hsegY' : Wall.IsSegmentList S'.sites Y.reverse := ⟨X.length, by
    change Y.reverse <+: (X ++ _).rotate X.length
    rw [List.rotate_append_length_eq, List.append_assoc]
    exact List.prefix_append _ _⟩
  have hTx' : Q.IsTransaction (Wall.deleteVertsSociety S' Z) := by
    obtain ⟨hp, hd, -⟩ := hTx
    refine ⟨fun P hP => ⟨(hp P hP).1, fun v hv hvs => (hp P hP).2 v hv ((hmem v).1 hvs)⟩, hd,
      {v | v ∈ X}, {v | v ∈ Y.reverse}, Wall.isSegmentList_to_isSegment hsegX',
      Wall.isSegmentList_to_isSegment hsegY', ?_, fun P hP => ?_⟩
    · rw [Set.disjoint_left]
      intro v hvX hvY
      exact Set.disjoint_left.mp hXY hvX (List.mem_reverse.mp hvY)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
      have hx : xs[i]'(hxs.symm ▸ hi) ∈ X := hxsX.subset (List.getElem_mem _)
      have hy : ys[i]'(hys.symm ▸ hi) ∈ Y.reverse :=
        List.mem_reverse.mpr (hysY.subset (List.getElem_mem _))
      rcases hends ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hx, h2 ▸ hy⟩
      · exact Or.inr ⟨h1 ▸ hy, h2 ▸ hx⟩
  have hPl : Wall.IsPlanarWithSegments (Wall.deleteVertsSociety S' Z) Q X Y.reverse :=
    ⟨hTx', hlen, hsegX', hsegY',
      Set.disjoint_left.mpr fun v hvX hvY =>
        Set.disjoint_left.mp hXY hvX (List.mem_reverse.mp hvY),
      Or.inl ⟨0, by
        change (X ++ Y.reverse).Sublist ((X ++ (Y.reverse ++ _)).rotate 0)
        rw [List.rotate_zero, ← List.append_assoc]; exact List.sublist_append_left _ _⟩,
      xs, ys, hxs, hys, hends, hxsX, List.reverse_sublist.mpr hysY⟩
  -- The strip is the same subgraph in both orders.
  have hmemZ : ∀ v, v ∈ (Wall.deleteVertsSociety S' Z).sites ↔
      v ∈ (Wall.deleteVertsSociety S Z).sites := hmem
  have hsub1 : Wall.stripSubgraph (Wall.deleteVertsSociety S' Z) Q X Y.reverse =
      Wall.stripSubgraph (Wall.deleteVertsSociety S Z) Q X Y :=
    letter_stripSubgraph_congr (S := Wall.deleteVertsSociety S Z)
      (S' := Wall.deleteVertsSociety S' Z) rfl hmemZ Q (fun _ => Iff.rfl)
      (fun _ => List.mem_reverse)
  have hsub2 : Wall.stripSubgraph (Wall.deleteVertsSociety S' Z) Q X Y.reverse =
      Wall.stripSubgraph (Wall.deleteVertsSociety S Z) Q X Y.reverse :=
    letter_stripSubgraph_congr (S := Wall.deleteVertsSociety S Z)
      (S' := Wall.deleteVertsSociety S' Z) rfl hmemZ Q (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hIso' : Wall.IsIsolatedTransaction (Wall.deleteVertsSociety S' Z) Q X Y.reverse := by
    unfold Wall.IsIsolatedTransaction
    rw [hsub1]
    exact hIso
  have hFlat' : Wall.IsFlatTransaction (Wall.deleteVertsSociety S' Z) Q X Y.reverse := by
    unfold Wall.IsFlatTransaction
    rw [letter_stripSociety_congr (S := Wall.deleteVertsSociety S Z)
      (S' := Wall.deleteVertsSociety S' Z) rfl Q hsub2]
    exact hFlat
  obtain ⟨st, hst_p, hst_v, hX'X, hY'Y, hV⟩ :=
    drawnIsolatedStrip_of_wall hS' Z hZ' hn hQlen hPl hIso' hFlat'
  rw [hsub1] at hV
  -- The runs `X'` and `Y'` of the new order are runs of `X` and `Y.reverse`.
  have hndS' : (X ++ (Y.reverse ++ S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y))).Nodup :=
    hS'.2.1
  have hX'ne : st.X' ≠ [] := by
    intro h; have := st.hX'_ends.1; rw [h] at this; simp at this
  have hY'ne : st.Y' ≠ [] := by
    intro h; have := st.hY'_ends.1; rw [h] at this; simp at this
  have hX'seg : Wall.IsSegmentList S.sites st.X' :=
    letterSeg_of_infix hsegX (letterSeg_infix_block hndS' (by simp [hYne]) st.hX'_seg hX'ne
      (fun v hv => hX'X.subset hv))
  have hrot : (X ++ (Y.reverse ++ S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y))).rotate
      X.length = Y.reverse ++ ((S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y)) ++ X) := by
    rw [List.rotate_append_length_eq, List.append_assoc]
  have hndR : (Y.reverse ++ ((S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y)) ++ X)).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.mpr hndS'
  have hBne : (S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y)) ++ X ≠ [] := by simp [hXne]
  have hY'seg : Wall.IsSegmentList S.sites st.Y' ∨ Wall.IsSegmentList S.sites st.Y'.reverse := by
    rcases st.hY'_seg with h | h
    · have h' := letterSeg_rotate h X.length
      change Wall.IsSegmentList ((X ++ _).rotate X.length) st.Y' at h'
      rw [hrot] at h'
      have hinf := letterSeg_infix_block hndR hBne h' hY'ne (fun v hv => hY'Y.subset hv)
      refine Or.inr (letterSeg_of_infix hsegY ?_)
      have := List.reverse_infix.mpr hinf
      rwa [List.reverse_reverse] at this
    · have h' := letterSeg_rotate h X.length
      change Wall.IsSegmentList ((X ++ _).rotate X.length) st.Y'.reverse at h'
      rw [hrot] at h'
      have hinf := letterSeg_infix_block hndR hBne h' (by simpa using hY'ne)
        (fun v hv => hY'Y.subset (List.mem_reverse.mp hv))
      refine Or.inl (letterSeg_of_infix hsegY ?_)
      exact List.reverse_infix.mp hinf
  exact ⟨
    { rails := st.rails, X' := st.X', Y' := st.Y', V_st := st.V_st, E_st := st.E_st,
      R_st := st.R_st, hX'_seg := hX'seg, hY'_seg := hY'seg, hXY'_disj := st.hXY'_disj,
      hX'_nd := st.hX'_nd, hY'_nd := st.hY'_nd, hX'_sub := st.hX'_sub, hY'_sub := st.hY'_sub,
      hX'_ends := st.hX'_ends, hY'_ends := st.hY'_ends, hV_sub := st.hV_sub,
      hE_sub := st.hE_sub, hE_ends := st.hE_ends, hrails_V := st.hrails_V,
      hrails_E := st.hrails_E, hsites_in := st.hsites_in,
      hsites_only := fun v hv hs => st.hsites_only v hv ((hmem v).2 hs),
      hisolated := st.hisolated, hR_rend := st.hR_rend, hR_ord := st.hR_ord },
    hst_p, hst_v, hX'X, hY'Y, hV⟩

/-! ## Lemma 10.6 for one crosscap family, as a drawn strip -/

/-- **Lemma 10.6 for one crosscap family** (`lem:strip-cuts`), in the form of
`wall_lemma_10_6_single_strip`: at most `a` deletions, and `n` original paths `sel` (in
order) whose strip is drawn. The paths run from the run `X'` of `X` to the run `Y'` of
`Y.reverse`. A letter has no guards. -/
theorem letter_crosscap_strip (hX : Wall.Lemma106CrosscapStatement)
    {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : Wall.IsOrthogonalCrosscapTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P X Y)
    (horder : Wall.lemma106A p * n ≤ P.paths.length)
    (hP_last : ∀ i : Fin P.paths.length, P.paths[i].last ∈ Y)
    (hP_Xsub : (List.ofFn fun i : Fin P.paths.length => P.paths[i].first).Sublist X)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r_pen : Fin (Wall.lemma106L p) := ⟨p + 17, by simp [Wall.lemma106L]⟩
    ∃ (Z : Finset ℕ) (sel : Fin n → Fin P.paths.length) (st : DrawnIsolatedStrip S Z n hn),
      Z.card ≤ Wall.lemma106A p ∧
      (∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites ∧ z ∉ (C r_pen).verts ∧
        z ∉ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts) ∧
      StrictMono sel ∧
      (∀ i : Fin n, (st.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n, (st.rails i).verts = P.paths[sel i].verts ∧
        (st.rails i).first = P.paths[sel i].first ∧
        (st.rails i).last = P.paths[sel i].last) ∧
      st.X'.Sublist X ∧ st.Y'.Sublist Y.reverse := by
  intro r_pen
  have hnoKp' : ¬ (Wall.completeGraph p).HasMinor S.graph := completeGraph_eq_wall p ▸ hnoKp
  obtain ⟨Z, Q, XQ, YQ, hZcard, hZmiss, hQlen, hQorig, hXQ_sub, hYQ_sub, hQcr, hQiso, hQflat, -⟩ :=
    hX T hS hR hCyl arcChoice hp hn hN hOT horder hnoKp' [] (by simp) (fun i => i.elim0)
      (by simp) (by simp)
  -- Keep only the deletions that are vertices: the others change nothing.
  let Z' : Finset ℕ := Z.filter (· < S.graph.n)
  have hZ'_sub : Z' ⊆ Z := Finset.filter_subset _ _
  have hdel_eq : Wall.deleteVertsSociety S Z' = Wall.deleteVertsSociety S Z := by
    unfold Wall.deleteVertsSociety
    have hE : deleteVertsGraph S.graph Z' = deleteVertsGraph S.graph Z := by
      unfold deleteVertsGraph; congr 1
      apply List.filter_congr; intro e he; have hlt := hS.1 e he; simp [Z', hlt.1, hlt.2]
    rw [hE]
  rw [← hdel_eq] at hQcr hQiso hQflat
  obtain ⟨st, hst_p, hst_v, hX'_sub, hY'_sub, -⟩ :=
    letterDrawnStrip_of_crosscap hS Z'
      (fun z hz => ⟨(Finset.mem_filter.mp hz).2, (hZmiss z (hZ'_sub hz)).1⟩)
      hn hQlen hQcr hQiso hQflat
  have hX_nd : X.Nodup := Wall.isSegmentList_nodup hS.2.1 hOT.1.2.2.1
  have horig_st : ∀ i : Fin n, ∃ p₀ ∈ P.paths,
      (st.rails i).verts = p₀.verts ∨ (st.rails i).verts = p₀.verts.reverse := by
    intro i
    have hiQ : i.1 < Q.paths.length := by omega
    obtain ⟨p₀, hp₀, hv0⟩ := hQorig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hst_v i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  obtain ⟨sel, hsel_mono, hsel_ends⟩ := matchSurvivingStripPaths hn hX_nd hOT.1.2.2.2.2.1
    (fun i => (hOT.1.1.1 _ (List.getElem_mem i.2)).1.1) hP_last hP_Xsub
    st (hX'_sub.trans hXQ_sub) horig_st
  exact ⟨Z', sel, st, le_trans (Finset.card_le_card hZ'_sub) hZcard,
    fun z hz => ⟨(Finset.mem_filter.mp hz).2, hZmiss z (hZ'_sub hz)⟩,
    hsel_mono, hst_p, hsel_ends, hX'_sub.trans hXQ_sub,
    hY'_sub.trans (List.reverse_sublist.mpr hYQ_sub)⟩

/-- **The strip of one crosscap family, as given** (Lemma 10.6, `lem:strip-cuts`).
For deletions `Z`, a choice `sel` of `n` paths of `P` and a drawn strip `st`, these are the facts
of `letter_crosscap_strip`: at most `a` deletions, none on a society vertex, on `C_{p+17}` or
outside it; `sel` is increasing; the paths of `st` are the paths `sel` in order; the paths run from
a run of `X` to a run of `Y.reverse`. The program of Lemma 10.7 makes these objects itself. -/
structure LetterCrossStripPost {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {p n : ℕ} (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C) (P : Transaction) (X Y : List ℕ)
    (Z : Finset ℕ) (sel : Fin n → Fin P.paths.length) (st : DrawnIsolatedStrip S Z n hn) :
    Prop where
  card : Z.card ≤ Wall.lemma106A p
  miss : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites ∧
    z ∉ (C ⟨p + 17, by simp [Wall.lemma106L]⟩).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨p + 17, by simp [Wall.lemma106L]⟩)
        (hN.avoids_center ⟨p + 17, by simp [Wall.lemma106L]⟩))).verts
  mono : StrictMono sel
  paths : ∀ i : Fin n, (st.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  orig : ∀ i : Fin n, (st.rails i).verts = P.paths[sel i].verts ∧
    (st.rails i).first = P.paths[sel i].first ∧ (st.rails i).last = P.paths[sel i].last
  X'_sub : st.X'.Sublist X
  Y'_sub : st.Y'.Sublist Y.reverse

/-- **Lemma 10.6 for one crosscap family gives a strip** with the facts of
`LetterCrossStripPost`. This is `letter_crosscap_strip`. -/
theorem letter_crosscap_strip_post (hX : Wall.Lemma106CrosscapStatement)
    {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : Wall.IsOrthogonalCrosscapTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P X Y)
    (horder : Wall.lemma106A p * n ≤ P.paths.length)
    (hP_last : ∀ i : Fin P.paths.length, P.paths[i].last ∈ Y)
    (hP_Xsub : (List.ofFn fun i : Fin P.paths.length => P.paths[i].first).Sublist X)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    ∃ (Z : Finset ℕ) (sel : Fin n → Fin P.paths.length) (st : DrawnIsolatedStrip S Z n hn),
      LetterCrossStripPost T hR arcChoice hn hN P X Y Z sel st := by
  obtain ⟨Z, sel, st, h1, h2, h3, h4, h5, h6, h7⟩ :=
    letter_crosscap_strip hX T hS hR hCyl arcChoice hp hn hN hOT horder hP_last hP_Xsub hnoKp
  exact ⟨Z, sel, st, h1, h2, h3, h4, h5, h6, h7⟩

end

end MinorDecomp
