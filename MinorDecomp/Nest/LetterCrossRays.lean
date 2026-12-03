module

public import MinorDecomp.Nest.Lemma107LetterRays
import MinorDecomp.Nest.LetterCrossRaysJoin

/-!
# The gap radial paths of a crosscap band (Lemma 10.7)

Formalizes the gap radial path fields of `BandSphereData` (`cut`, `join`, `enter`, `enter_le`,
`join_lt_cut`, `cut_opening`, `contacts`, `ray_off`, `enter_out`, `ray_cells`, `ray_orth`,
`join_last`, `gap_order`, `leg_outside`) for a crosscap band in Lemma 10.7 (`lem:band-step`) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026).

## Main results

* `crossRays_without_R_node`: proves unconditionally (from the exact hypotheses of
  `LetterCrossRaysStatement`) all 11 conjuncts of `LetterCrossRaysStatement` except the two
  `R.map.IsNode` clauses of `join_last`.
* `crossRays_of_topNodes` and `crossRays_of_annulusNodes`: prove the full 11-conjunct conclusion
  of `LetterCrossRaysStatement` once `RingCropData` / `LetterCrossRaysStatement` supplies the
  missing node-preservation bridge `∀ v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts,
  su.ext.rc.M_out.IsNode v ↔ R.map.IsNode v`.
-/

namespace MinorDecomp

public section

/-- **Crosscap gap radial paths without the missing `R.map.IsNode` bridge** (Lemma 10.7). Proves
unconditionally from the exact hypotheses of `LetterCrossRaysStatement` that `cut`, `join`, and
`enter` exist satisfying all 11 conjuncts except the `R.map.IsNode` clauses of `join_last` (which
require `su.ext.rc.M_out.IsNode v ↔ R.map.IsNode v` on the outer annulus). -/
theorem crossRays_without_R_node
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (_hP : T.IsRays hR arcChoice hN hs P)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (_hgap : ∀ o, StrictMono (gap o))
    {mP : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (_hsfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (_hsrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++
      su.prep.inG2.reverse ++ [su.yR'] ++ su.Rs.reverse)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u) :
    ∃ (cut join enter : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ),
      (∀ o k, enter o k ≤ join o k) ∧
      (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
      (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
        (P (gap o k)).verts.getD (cut o k) 0 ∈
          (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
        ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .crosscap).openings,
          (P (gap o k)).verts.getD j 0 ∉ sph.ports) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (sph.D i).verts ↔
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
        ∀ j < (P (gap o k)).verts.length,
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
          j < cut o k) ∧
      (∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
        ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ sph.insideV (BandSphere.top n)) ∧
      (∀ o k, sph.M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
        ((P (gap o k)).verts.getD (enter o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∨
          ∃ z, sph.M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
            sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut)) ∧
      (∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
        ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) (sph.D i)) ∧
      (∀ o k, (P (gap o k)).verts.getD (join o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∧
        sph.M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        ∀ j, join o k < j → j ≤ cut o k →
          (P (gap o k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
          ¬ sph.M.IsNode ((P (gap o k)).verts.getD j 0)) ∧
      (∀ o (i : Fin (3 * n + 2)),
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts ∨
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts.reverse) ∧
      (∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
        v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
          have := bandStep_g_room hn hc_room; wr_omega⟩).verts) := by
  classical
  let o0 : Fin (BandKind.letter .crosscap).openings := ⟨0, by decide⟩
  have ho_eq : ∀ o : Fin (BandKind.letter .crosscap).openings, o = o0 := fun ⟨v, hv⟩ =>
    Fin.ext (by change v < 1 at hv; change v = 0; wr_omega)
  -- For each `k : Fin (nG o0)`, define `join0 k` as the largest index `< su.cyc.fg2 k` on
  -- `sph.D (BandSphere.top n)` that is a node of `sph.M`.
  let topNodes (k : Fin (nG o0)) : Finset ℕ :=
    (Finset.range (su.cyc.fg2 k)).filter fun j =>
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode ((P (gap o0 k)).verts.getD j 0)
  have htop_ne : ∀ k : Fin (nG o0), (topNodes k).Nonempty := fun k => by
    obtain ⟨j, hj, hD_j, hN_j⟩ :=
      CrossRays.exists_sph_node_on_top su ch X sph hsM hsft hscs hD hports k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hD_j, hN_j⟩⟩
  let join0 : Fin (nG o0) → ℕ := fun k => (topNodes k).max' (htop_ne k)
  have hjoin0_lt : ∀ k, join0 k < su.cyc.fg2 k := fun k =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).1
  have hjoin0_D : ∀ k, (P (gap o0 k)).verts.getD (join0 k) 0 ∈ (sph.D (BandSphere.top n)).verts :=
    fun k => (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).2.1
  have hjoin0_node : ∀ k, sph.M.IsNode ((P (gap o0 k)).verts.getD (join0 k) 0) :=
    fun k => (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).2.2
  have hjoin0_max : ∀ k j, join0 k < j → j ≤ su.cyc.fg2 k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      ¬ sph.M.IsNode ((P (gap o0 k)).verts.getD j 0) := by
    intro k j hgt hle hjD hjN
    have hj_lt : j < su.cyc.fg2 k := by
      have hj_vlt : j < (P (gap o0 k)).verts.length := lt_of_le_of_lt hle (su.cyc.hfg2 k)
      have hjC := ((CrossRays.contacts su sph hD k (BandSphere.top n)).1 j hle).mp hjD
      exact (CrossRays.contacts su sph hD k (BandSphere.top n)).2 j hj_vlt hjC
    have hmem : j ∈ topNodes k :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hjD, hjN⟩
    have hle' : j ≤ join0 k := Finset.le_max' (topNodes k) j hmem
    wr_omega
  let cut : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ :=
    fun ⟨v, hv⟩ => match v, hv with
      | 0, _ => fun k => su.cyc.fg2 k
      | _ + 1, hv => absurd hv (by change ¬ _ + 1 < 1; wr_omega)
  let join : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ :=
    fun ⟨v, hv⟩ => match v, hv with
      | 0, _ => fun k => join0 k
      | _ + 1, hv => absurd hv (by change ¬ _ + 1 < 1; wr_omega)
  refine ⟨cut, join, join, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o k; exact le_refl _
  · intro o k
    rcases ho_eq o with rfl
    exact ⟨hjoin0_lt k, su.cyc.hfg2 k⟩
  · intro o k
    rcases ho_eq o with rfl
    have hco := CrossRays.cut_opening su sph hports k
    exact ⟨hco.1, hco.2.1, fun j hj _ => hco.2.2 j hj⟩
  · intro o k i
    rcases ho_eq o with rfl
    exact CrossRays.contacts su sph hD k i
  · intro o k j hj
    rcases ho_eq o with rfl
    exact ⟨CrossRays.ray_off su Z hZ k j hj, fun o' ho' => absurd (ho_eq o') ho'⟩
  · intro o k
    rcases ho_eq o with rfl
    exact ⟨hjoin0_node k, Or.inl (hjoin0_D k)⟩
  · intro o k
    rcases ho_eq o with rfl
    exact CrossRays.ray_cells su ch X sph hsM hsft hscs hD k (le_of_lt (hjoin0_lt k))
      (hjoin0_D k) (hjoin0_node k)
  · intro o k i
    rcases ho_eq o with rfl
    exact CrossRays.ray_orth su sph hD k (le_of_lt (hjoin0_lt k)) (hjoin0_D k) i
  · intro o k
    rcases ho_eq o with rfl
    exact ⟨hjoin0_D k, hjoin0_node k, hjoin0_max k⟩
  · intro o i
    rcases ho_eq o with rfl
    exact Or.inl (CrossRays.gap_order su sph hD i)
  · intro o k
    rcases ho_eq o with rfl
    exact CrossRays.leg_outside su sph hD k (le_of_lt (hjoin0_lt k)) (hjoin0_D k)

/-- **The gap radial paths of a crosscap band** (Lemma 10.7), given the
pointwise node-preservation bridge `su.ext.rc.M_out.IsNode ↔ R.map.IsNode` on the contacts with
`sph.D (BandSphere.top n)`. -/
theorem crossRays_of_topNodes
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    {mP : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hsrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++
      su.prep.inG2.reverse ++ [su.yR'] ++ su.Rs.reverse)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u)
    (hTop_node : ∀ (k : Fin (nG ⟨0, by decide⟩)) (j : ℕ), j ≤ su.cyc.fg2 k →
      (P (gap ⟨0, by decide⟩ k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      (su.ext.rc.M_out.IsNode ((P (gap ⟨0, by decide⟩ k)).verts.getD j 0) ↔
        R.map.IsNode ((P (gap ⟨0, by decide⟩ k)).verts.getD j 0))) :
    ∃ (cut join enter : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ),
      (∀ o k, enter o k ≤ join o k) ∧
      (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
      (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
        (P (gap o k)).verts.getD (cut o k) 0 ∈
          (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
        ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .crosscap).openings,
          (P (gap o k)).verts.getD j 0 ∉ sph.ports) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (sph.D i).verts ↔
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
        ∀ j < (P (gap o k)).verts.length,
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
          j < cut o k) ∧
      (∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
        ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ sph.insideV (BandSphere.top n)) ∧
      (∀ o k, sph.M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
        ((P (gap o k)).verts.getD (enter o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∨
          ∃ z, sph.M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
            sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut)) ∧
      (∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
        ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) (sph.D i)) ∧
      (∀ o k, (P (gap o k)).verts.getD (join o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∧
        R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        sph.M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        ∀ j, join o k < j → j ≤ cut o k →
          (P (gap o k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
          ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
          ¬ sph.M.IsNode ((P (gap o k)).verts.getD j 0)) ∧
      (∀ o (i : Fin (3 * n + 2)),
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts ∨
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts.reverse) ∧
      (∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
        v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
          have := bandStep_g_room hn hc_room; wr_omega⟩).verts) := by
  obtain ⟨cut, join, enter, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    crossRays_without_R_node T hR arcChoice hn hs hN hc_room P hP nG gap hgap P_paths radX₀
      radY₀ su ch X sph hsM hsfo hsft hscs hsrefs hD hports Z hZ
  have ho_eq : ∀ o : Fin (BandKind.letter .crosscap).openings, o = ⟨0, by decide⟩ :=
    fun ⟨v, hv⟩ => Fin.ext (by change v < 1 at hv; change v = 0; wr_omega)
  -- Check that `cut ⟨0, _⟩ k = su.cyc.fg2 k` from `h3` (`cut_opening`) and `su.cyc.hG2_trim`!
  have hcut_eq : ∀ k : Fin (nG ⟨0, by decide⟩), cut ⟨0, by decide⟩ k = su.cyc.fg2 k := by
    intro k
    have hc := h3 ⟨0, by decide⟩ k
    have hco := CrossRays.cut_opening su sph hports k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hco.2.2 _ hlt hc.1
    · exact hc.2.2 _ hgt ⟨0, by decide⟩ hco.1
  refine ⟨cut, join, enter, h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11⟩
  intro o k
  rcases ho_eq o with rfl
  obtain ⟨hD_j, hN_j, hmax⟩ := h9 ⟨0, by decide⟩ k
  have hle_j : join ⟨0, by decide⟩ k ≤ su.cyc.fg2 k := by
    rw [← hcut_eq k]; exact le_of_lt (h2 ⟨0, by decide⟩ k).1
  have hiff_j :=
    (CrossRays.sph_node_iff_out su ch X sph hsM hsft hscs hD k hle_j hD_j).trans
      (hTop_node k (join ⟨0, by decide⟩ k) hle_j hD_j)
  refine ⟨hD_j, hiff_j.mp hN_j, hN_j, fun j hj1 hj2 hjD => ?_⟩
  have hj2' : j ≤ su.cyc.fg2 k := hcut_eq k ▸ hj2
  have hiff :=
    (CrossRays.sph_node_iff_out su ch X sph hsM hsft hscs hD k hj2' hjD).trans
      (hTop_node k j hj2' hjD)
  have hnsph := hmax j hj1 hj2 hjD
  exact ⟨fun hR_n => hnsph (hiff.mpr hR_n), hnsph⟩

/-- **The gap radial paths of a crosscap band** (Lemma 10.7), given the
outer-annulus node-preservation bridge `su.ext.rc.M_out.IsNode ↔ R.map.IsNode` on
`T.outerSubgraph arcChoice su.ext.rc.Γ_g`. -/
theorem crossRays_of_annulusNodes
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    {mP : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hsrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++
      su.prep.inG2.reverse ++ [su.yR'] ++ su.Rs.reverse)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u)
    (hM_out_node : ∀ v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts,
      su.ext.rc.M_out.IsNode v ↔ R.map.IsNode v) :
    ∃ (cut join enter : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ),
      (∀ o k, enter o k ≤ join o k) ∧
      (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
      (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
        (P (gap o k)).verts.getD (cut o k) 0 ∈
          (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
        ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .crosscap).openings,
          (P (gap o k)).verts.getD j 0 ∉ sph.ports) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (sph.D i).verts ↔
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
        ∀ j < (P (gap o k)).verts.length,
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
          j < cut o k) ∧
      (∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
        ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ sph.insideV (BandSphere.top n)) ∧
      (∀ o k, sph.M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
        ((P (gap o k)).verts.getD (enter o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∨
          ∃ z, sph.M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
            sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut)) ∧
      (∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
        ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) (sph.D i)) ∧
      (∀ o k, (P (gap o k)).verts.getD (join o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∧
        R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        sph.M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        ∀ j, join o k < j → j ≤ cut o k →
          (P (gap o k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
          ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
          ¬ sph.M.IsNode ((P (gap o k)).verts.getD j 0)) ∧
      (∀ o (i : Fin (3 * n + 2)),
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts ∨
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts.reverse) ∧
      (∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
        v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
          have := bandStep_g_room hn hc_room; wr_omega⟩).verts) :=
  crossRays_of_topNodes T hR arcChoice hn hs hN hc_room P hP nG gap hgap P_paths radX₀ radY₀ su
    ch X sph hsM hsfo hsft hscs hsrefs hD hports Z hZ fun k j hj _ => by
      have hfg := su.cyc.hfg2 k
      have hj_lt : j < (P (gap ⟨0, by decide⟩ k)).verts.length := lt_of_le_of_lt hj hfg
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact hM_out_node _ ((su.cyc.hG2_trim k).2.2.2.1.2.2.2.1 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩))

end

end MinorDecomp
