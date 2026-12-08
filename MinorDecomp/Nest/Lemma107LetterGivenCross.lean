module

public import MinorDecomp.Nest.Lemma107LetterGivenIso
public import MinorDecomp.Nest.Lemma107LetterInput
public import MinorDecomp.Nest.LetterCrossInput
public import MinorDecomp.Nest.Lemma107LetterRays
public import MinorDecomp.Nest.LetterCrossRays
public import MinorDecomp.Nest.Lemma107LetterCrossSetup
public import MinorDecomp.Nest.Lemma107LetterFar
public import MinorDecomp.Nest.LetterCrossHostNodes
public import MinorDecomp.Nest.Lemma107BandResult
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere data of a crosscap band, at given level cycles, sphere, radial paths, and host

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) produces a `BandSphereData` for
one crosscap band from its given objects:

* `su : LetterCrossSetup ...` (carrying the restricted graph, strip, rectangle, level cycles
  `su.cyc`, and refined maps);
* `sph : BandSphere S.graph n` (the given traced child sphere, with its level-cycle traces `sph.Γ`);
* `rays : LetterCrossRaysData ... sph` (the given gap radial path indices `cut`, `join`, `enter`);
* `H : LetterHost S su.Zs su.Vout su.Eout sph .crosscap` (the given host rendition and hole).

## Main definitions and theorems

* `LetterCrossRaysData`: bundles the given radial path indices `cut`, `join`, `enter` and their 11
  facts for a given traced sphere `sph`, with transport along `NodeMapIso` (`transportIso`), trace
  uniqueness (`transportTraces`), and uniqueness of `cut` / `join`.
* `LetterCrossGiven`: bundles `sph`, `rays`, `H`, and the facts needed on `sph` (no chords, cycle,
  or host-existence statements).
* `letterCrossData_of_given`: constructs `BandSphereData` directly with every given object in its
  corresponding field (`d.Z`, `d.g`, `d.Vout`, `d.Eout`, `d.sph`, `d.cut`, `d.join`, `d.enter`,
  `d.sel`, `d.host`, `d.hole`).
* `LetterCrossGiven.ofRingIso` and `LetterCrossGiven.ofRing`: build `LetterCrossGiven` when `sph`
  is isomorphic (`NodeMapIso`) or equal to the child sphere of a piece cycle `X`, using
  `LetterCrossEncloseStatement` and `letterCrossInput`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Path and setup helpers -/

/-- A path read from a list at an index, with the empty path as default, is in the list once it
has a vertex. -/
theorem letter_getD_mem_of_vert {L : List Path} {i v : ℕ} (hv : v ∈ (L.getD i ⟨[], []⟩).verts) :
    L.getD i ⟨[], []⟩ ∈ L := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by wr_omega)] at hv
    simp at hv

/-- A vertex of a subpath is a vertex of the path. -/
theorem letter_mem_of_mem_subpath {Q : Path} {lo hi v : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < Q.verts.length) (h : v ∈ (Q.subpath lo hi).verts) : v ∈ Q.verts := by
  obtain ⟨q, -, -, hq, rfl⟩ := (Path.mem_subpath_verts_iff hlo hhi v).mp h
  exact List.getElem_mem hq

/-- An end of an edge of a path is a vertex of the path. -/
theorem letter_edge_end_mem {G : Graph} {V E : Set ℕ} {Q : Path} (hQ : Q.IsPathIn G V E) {e : ℕ}
    (he : e ∈ Q.edges) (h : e < G.m) :
    (G.edge ⟨e, h⟩).1 ∈ Q.verts ∧ (G.edge ⟨e, h⟩).2 ∈ Q.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨h', -, hj⟩ := hQ.2.2.2.2 ⟨i, hi⟩
  have hlen := hQ.2.2.1
  have m1 : Q.verts.getD i 0 ∈ Q.verts := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have m2 : Q.verts.getD (i + 1) 0 ∈ Q.verts := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ m1, e2 ▸ m2⟩
  · exact ⟨e1 ▸ m2, e2 ▸ m1⟩

/-- The tail of a reversed suffix lies in the tail of the reversed list. -/
theorem letter_tail_rev_drop {l : List ℕ} {a v : ℕ} (h : v ∈ (l.drop a).reverse.tail) :
    v ∈ l.reverse.tail := by
  obtain ⟨t, ht⟩ := List.reverse_prefix.mpr (List.drop_suffix a l)
  rw [← ht]
  generalize (l.drop a).reverse = m at h
  cases m with
  | nil => simp at h
  | cons x r =>
    simp only [List.cons_append, List.tail_cons] at h ⊢
    exact List.mem_append_left _ h

/-- A vertex of a path middle is a vertex of the full path. -/
theorem letterMid_mem_full {X Mid Y : Path} {ax bx ay by_ : ℕ} (hax : ax ≤ bx)
    (hbx : bx < X.verts.length) (hay : ay ≤ by_) {v : ℕ}
    (h : v ∈ (letterMid X ax bx Mid Y ay by_).verts) :
    v ∈ (letterMid X 0 bx Mid Y 0 by_).verts := by
  simp only [letterMid, Path.append, Path.reverse, List.mem_append] at h ⊢
  rcases h with (h | h) | h
  · left; left
    obtain ⟨q, -, hq2, hq, rfl⟩ := (Path.mem_subpath_verts_iff hax hbx _).mp h
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) hbx _).mpr ⟨q, Nat.zero_le _, hq2, hq, rfl⟩
  · exact Or.inl (Or.inr h)
  · right
    have hdrop : (Y.subpath ay by_).verts = (Y.subpath 0 by_).verts.drop ay := by
      apply List.ext_getElem
      · simp only [Path.subpath_verts_length, List.length_drop]; wr_omega
      · intro d h1 h2
        simp only [Path.subpath, List.getElem_map, List.getElem_range, List.getElem_drop]
        congr 1; wr_omega
    rw [hdrop] at h
    exact letter_tail_rev_drop h

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path} {radG1 : Fin g1 → Path}
  {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

include su in
theorem disj_XG2 (i : Fin mP) (j : Fin g2) :
    Disjoint {v | v ∈ (radX₀ i).verts} {v | v ∈ (radG2 j).verts} := by
  have h := su.allRad_disj i.1 (mP + g1 + mP + j.1) (by wr_omega) (by wr_omega) (by wr_omega)
  rwa [letterAllRad_X, letterAllRad_G2] at h

include su in
theorem disj_YG2 (i : Fin mP) (j : Fin g2) :
    Disjoint {v | v ∈ (radY₀ i).verts} {v | v ∈ (radG2 j).verts} := by
  have h := su.allRad_disj (mP + g1 + i.1) (mP + g1 + mP + j.1) (by wr_omega) (by wr_omega)
    (by wr_omega)
  rwa [letterAllRad_Y, letterAllRad_G2] at h

/-- **A gap radial path misses the full paths before it reaches `Ω_g`.** -/
theorem gapPre_off_rail (j : Fin g2) {q : ℕ} (hq : q ≤ su.cyc.fg2 j) (k : Fin (8 * n)) :
    (radG2 j).verts.getD q 0 ∉ (P_paths (su.ext.sel k)).verts := by
  intro hv
  have hqlt : q < (radG2 j).verts.length := lt_of_le_of_lt hq (su.cyc.hfg2 j)
  rw [List.getD_eq_getElem _ _ hqlt] at hv
  have hmemG : (radG2 j).verts[q] ∈ (radG2 j).verts := List.getElem_mem _
  have hv' := (su.prep.hfull_verts k _).mpr hv
  simp only [Path.append, Path.reverse, List.mem_append] at hv'
  have hX : ∀ {w : ℕ}, w ∈ ((radX₀ (su.ext.sel k)).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts →
      w ∈ (radX₀ (su.ext.sel k)).verts := fun h =>
    letter_mem_of_mem_subpath (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbX0 _)) h
  have hY : ∀ {w : ℕ}, w ∈ ((radY₀ (su.ext.sel k)).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts →
      w ∈ (radY₀ (su.ext.sel k)).verts := fun h =>
    letter_mem_of_mem_subpath (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _)) h
  rcases hv' with (h1 | h2) | h3
  · exact Set.disjoint_left.mp (su.disj_XG2 (su.ext.sel k) j) (hX h1) hmemG
  · have hr := List.mem_of_mem_tail h2
    by_cases hf : (radG2 j).verts[q] = su.cX k
    · exact Set.disjoint_left.mp (su.disj_XG2 (su.ext.sel k) j) (hf ▸ hX (su.cX_mem_pre k))
        hmemG
    by_cases hl : (radG2 j).verts[q] = su.cY k
    · exact Set.disjoint_left.mp (su.disj_YG2 (su.ext.sel k) j) (hl ▸ hY (su.cY_mem_pre k))
        hmemG
    obtain ⟨hin, hΩ⟩ := su.rail_inner hr hf hl
    have hout : (radG2 j).verts[q] ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
      (su.cyc.hG2_trim j).2.2.2.1.2.2.2.1 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (su.cyc.hfg2 j) _).mpr
          ⟨q, Nat.zero_le _, hq, hqlt, rfl⟩)
    exact hΩ (su.inOut hin.inner hout)
  · exact Set.disjoint_left.mp (su.disj_YG2 (su.ext.sel k) j)
      (hY (List.mem_reverse.mp (List.mem_of_mem_tail h3))) hmemG

/-- The first contact of a gap radial path with `Ω_g` is an opening node, in the second gap. -/
theorem fg2_port (j : Fin g2) :
    (radG2 j).verts.getD (su.cyc.fg2 j) 0 ∈ su.openPorts := by
  rw [List.getD_eq_getElem _ _ (su.cyc.hfg2 j)]
  have h := su.prep.hG2_mem_inG2 j _ (List.getElem_mem _) (su.cyc.hG2_trim j).1
  simp [h]

end LetterCrossSetup

/-! ## 2. Given gap radial paths for a letter band -/

/-- **Given gap radial path indices for a letter band** (`lk ∈ {.crosscap, .handle}`), bundling
`cut`, `join`, `enter` together with the 11 facts required by `BandSphereData` for a given traced
sphere `sph`. -/
structure LetterRaysData (lk : SurfaceLetter) {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n)
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (nG : Fin (BandKind.letter lk).openings → ℕ)
    (gap : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → Fin K)
    (Z : Finset ℕ) (sph : BandSphere S.graph n) where
  cut : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → ℕ
  join : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → ℕ
  enter : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → ℕ
  enter_le : ∀ o k, enter o k ≤ join o k
  join_lt_cut : ∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length
  cut_opening : ∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
    (P (gap o k)).verts.getD (cut o k) 0 ∈
      (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
    ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter lk).openings,
      (P (gap o k)).verts.getD j 0 ∉ sph.ports
  contacts : ∀ o k (i : Fin (3 * n + 2)),
    (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (sph.D i).verts ↔
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
    ∀ j < (P (gap o k)).verts.length,
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
      j < cut o k
  ray_off : ∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
    ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ sph.insideV (BandSphere.top n)
  enter_out : ∀ o k, sph.M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
    ((P (gap o k)).verts.getD (enter o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∨
      ∃ z, sph.M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
        sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut)
  ray_cells : ∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
    ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges
  ray_orth : ∀ o k (i : Fin (3 * n + 2)),
    IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) (sph.D i)
  join_last : ∀ o k, (P (gap o k)).verts.getD (join o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∧
    R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    sph.M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    ∀ j, join o k < j → j ≤ cut o k →
      (P (gap o k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
      ¬ sph.M.IsNode ((P (gap o k)).verts.getD j 0)
  gap_order : ∀ o (i : Fin (3 * n + 2)),
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
      (sph.D i).verts ∨
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
      (sph.D i).verts.reverse
  leg_outside : ∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
    v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
      have := bandStep_g_room hn hc_room; wr_omega⟩).verts

namespace LetterRaysData

/-- Transport `LetterRaysData` back across `BandSphere.transportIso`, keeping the exact same
`cut`, `join`, `enter`. -/
def transportIsoBack {lk : SurfaceLetter} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n}
    {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {K : ℕ} {P : Fin K → Path} {nG : Fin (BandKind.letter lk).openings → ℕ}
    {gap : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → Fin K} {Z : Finset ℕ}
    {sph : BandSphere S.graph n} {M₂ : NodeMap} (e : NodeMapIso sph.M M₂)
    (r : LetterRaysData lk T hR arcChoice hn hs hN hc_room P nG gap Z (sph.transportIso e)) :
    LetterRaysData lk T hR arcChoice hn hs hN hc_room P nG gap Z sph where
  cut := r.cut
  join := r.join
  enter := r.enter
  enter_le := r.enter_le
  join_lt_cut := r.join_lt_cut
  cut_opening := r.cut_opening
  contacts := r.contacts
  ray_off o k j hj := by
    obtain ⟨h1, h2⟩ := r.ray_off o k j hj
    exact ⟨h1, fun o' ho' => by rw [← BandSphere.transportIso_insideV sph e]; exact h2 o' ho'⟩
  enter_out o k := by
    obtain ⟨hnode, hdisj⟩ := r.enter_out o k
    refine ⟨(e.isNode_iff _).mp hnode, ?_⟩
    rcases hdisj with hD | ⟨y, hlab, hsfs⟩
    · exact Or.inl hD
    · obtain ⟨x, rfl⟩ := e.e.surjective y
      exact Or.inr ⟨x, (e.map_lab x).symm.trans hlab,
        (e.sameFaceSide_iff (sph.Γ (BandSphere.top n)) x sph.fOut).mp hsfs⟩
  ray_cells := r.ray_cells
  ray_orth := r.ray_orth
  join_last o k := by
    obtain ⟨hD, hR_n, hM_n, hmax⟩ := r.join_last o k
    exact ⟨hD, hR_n, (e.isNode_iff _).mp hM_n, fun j hj1 hj2 hjD =>
      ⟨(hmax j hj1 hj2 hjD).1, fun h => (hmax j hj1 hj2 hjD).2 ((e.isNode_iff _).mpr h)⟩⟩
  gap_order := r.gap_order
  leg_outside := r.leg_outside

end LetterRaysData

/-- **Given gap radial path indices for a crosscap band.** -/
abbrev LetterCrossRaysData := @LetterRaysData .crosscap

/-- Transport `LetterCrossRaysData` back across `BandSphere.transportIso`, keeping the exact same
`cut`, `join`, `enter`. -/
abbrev LetterCrossRaysData.transportIsoBack := @LetterRaysData.transportIsoBack .crosscap

/-- Shared `BandSphereData` assembly for a letter band (`lk ∈ {.crosscap, .handle}`), keeping every
given object definitionally in its corresponding field. -/
abbrev letterBandData_of_parts (lk : SurfaceLetter) (o0 : Fin (BandKind.letter lk).openings)
    {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    {r : ℕ} (blk : Fin ((BandKind.letter lk).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter lk).openings → ℕ)
    (gap : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → Fin K)
    (Z : Finset ℕ) (hZ_card : Z.card ≤ Wall.lemma106A p)
    (hZ_sub : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites)
    (Vout Eout : Set ℕ)
    (hVout_sub : ∀ v ∈ Vout, v < S.graph.n ∧ v ∉ Z)
    (hEout_sub : ∀ e ∈ Eout, ∃ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ Vout ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vout)
    (sph : BandSphere S.graph n)
    (rays : LetterRaysData lk T hR arcChoice hn hs hN hc P nG gap Z sph)
    (H : LetterHost S Z Vout Eout sph lk)
    (hcontact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ Z →
      (S.graph.edge ⟨e, h⟩).2 ∉ Z → e ∉ Eout →
      ((S.graph.edge ⟨e, h⟩).1 ∈ Vout → (S.graph.edge ⟨e, h⟩).1 ∈ sph.ports) ∧
      ((S.graph.edge ⟨e, h⟩).2 ∈ Vout → (S.graph.edge ⟨e, h⟩).2 ∈ sph.ports))
    (hports_Vout : ∀ v ∈ sph.ports, v ∈ Vout)
    (hsph_Z : (∀ v, sph.M.IsNode v → v ∉ Z) ∧ (∀ c ∈ sph.cells, ∀ v ∈ c.verts, v ∉ Z))
    (hcells_Eout : ∀ c ∈ sph.cells, ∀ e ∈ c.edges, e ∉ Eout)
    (hVout_meet : ∀ v ∈ Vout, (sph.M.IsNode v ∨ ∃ c ∈ sph.cells, v ∈ c.verts) → v ∈ sph.ports)
    (hsites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ v ∉ sph.insideV (BandSphere.top n))
    (hDcyc_parts : ∀ (i : Fin (3 * n + 2)) v, v ∈ (sph.D i).verts →
      v ∈ (C ⟨c.1 + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts ∨
      ∃ Q ∈ L, v ∈ Q.verts)
    (henclose : ∀ (i : Fin (3 * n + 2)), i.1 < 3 * n →
      (∀ v ∈ sph.insideV i, v ∈ (T.ringInner hR arcChoice hN
        ⟨c.1 + Wall.lemma106L p + 1 + i.1 + 2, by
          have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts) ∧
      ∀ e ∈ sph.insideE i, e ∈ (T.ringInner hR arcChoice hN
        ⟨c.1 + Wall.lemma106L p + 1 + i.1 + 2, by
          have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).edges)
    (henclose_out :
      (∀ v ∈ Vout, v ∈ (T.ringInner hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc; wr_omega⟩).verts) ∧
      ∀ e ∈ Eout, e ∈ (T.ringInner hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc; wr_omega⟩).edges)
    (sel : Fin (BandKind.letter lk).families → Fin n → Fin r)
    (hsel_mono : ∀ φ, StrictMono (sel φ))
    (hrail_avoid : ∀ φ (t : Fin n),
      (∀ v ∈ (letterPath L r φ.1 (sel φ t).1).verts,
        v ∉ Z ∧ v ∉ Vout ∧
        ∀ o : Fin (BandKind.letter lk).openings,
          v ∉ sph.insideV (BandSphere.top n) ∧
          ∀ k : Fin (nG o), v ∉ ((P (gap o k)).subpath 0 (rays.cut o k)).verts) ∧
      ∀ e ∈ (letterPath L r φ.1 (sel φ t).1).edges, e ∉ Eout)
    (htop_order : ∀ w : Fin (nG o0) → ℕ,
      (∀ k, w k ∈ ((P (gap o0 k)).subpath (rays.enter o0 k) (rays.cut o0 k)).verts ∧
        w k ∈ (sph.D (BandSphere.top n)).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList) :
    BandSphereData wallBandStepD p n T hR arcChoice hN P c.1 (.letter lk) r blk L []
      [] nG gap :=
  have hopen : (BandKind.letter lk).openings = 1 := by cases lk <;> rfl
  have h01 : ∀ o : Fin (BandKind.letter lk).openings, o = o0 := fun ⟨v, hv⟩ =>
    Fin.ext (by have hv' : v < 1 := hopen ▸ hv; have h0 : o0.1 < 1 := hopen ▸ o0.2; wr_omega)
  { Z := Z
    Z_card := hZ_card.trans (by
      have := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
      unfold wallBandStepD; wr_omega)
    Z_nonsociety := hZ_sub
    g := c.1 + Wall.lemma106L p + 1
    g_lt := bandStep_g_room hn hc
    crop_lt := by wr_omega
    g_le := bandStepD_ring_budget (wall_lemma106A_pos p) hn
    Vout := Vout
    Eout := Eout
    Vout_sub := hVout_sub
    Eout_sub := hEout_sub
    sph := fun _ => sph
    contact := fun e h hz1 hz2 he =>
      let ⟨h1, h2⟩ := hcontact e h hz1 hz2 he
      ⟨fun hv => ⟨o0, h1 hv⟩, fun hv => ⟨o0, h2 hv⟩⟩
    ports_Vout := fun _ => hports_Vout
    sph_Z := fun _ => hsph_Z
    cells_Eout := fun _ => hcells_Eout
    Vout_meet := fun _ => hVout_meet
    sites_out := fun v hv => ⟨(hsites_out v hv).1, fun _ => (hsites_out v hv).2⟩
    top_disj := fun o o' h => absurd ((h01 o).trans (h01 o').symm) h
    foreign := fun o o' h => absurd ((h01 o).trans (h01 o').symm) h
    Dcyc_parts := fun _ => hDcyc_parts
    enclose := fun _ => henclose
    enclose_out := henclose_out
    cut := rays.cut
    join := rays.join
    enter := rays.enter
    enter_le := rays.enter_le
    join_lt_cut := rays.join_lt_cut
    cut_opening := rays.cut_opening
    contacts := rays.contacts
    ray_off := rays.ray_off
    enter_out := rays.enter_out
    ray_cells := rays.ray_cells
    ray_orth := rays.ray_orth
    join_last := rays.join_last
    gap_order := rays.gap_order
    leg_outside := rays.leg_outside
    sel := sel
    sel_mono := hsel_mono
    rail_avoid := hrail_avoid
    guard_meets := fun j hj => absurd hj (Nat.not_lt_zero _)
    host := H.host
    hole := fun _ => H.hole
    host_rend := H.host_rend
    host_euler := H.host_euler
    host_orient := H.host_orient
    hole_inj := fun a b _ => (h01 a).trans (h01 b).symm
    hole_disj := fun o₁ o₂ h => absurd ((h01 o₁).trans (h01 o₂).symm) h
    host_ordinary := fun i hi => H.host_ordinary i (hi o0)
    rev := fun _ => false
    hole_ports := fun _ => by simpa using H.hole_ports
    hole_verts := fun _ => H.hole_verts
    hole_edges := fun _ => H.hole_edges
    top_order := fun o w hw => by
      obtain rfl := h01 o
      rw [H.hole_ports]
      exact htop_order w hw }

/-! ## 3. Given sphere, radial paths, and host for a crosscap band -/

/-- **Given sphere, radial paths, and host of a crosscap band** (Lemma 10.7). Bundles the
given traced sphere `sph` (with its level cycles `sph.D` and traces `sph.Γ`), the given gap radial
path indices `rays`, the given host `H : LetterHost ...`, and the mathematical properties connecting
`sph` to the setup `su`. -/
structure LetterCrossGiven {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k))) where
  /-- The given traced child sphere. -/
  sph : BandSphere S.graph n
  /-- The given gap radial path indices `(cut, join, enter)` and their facts. -/
  rays : LetterCrossRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph
  /-- The given host rendition and vortex cell. -/
  H : LetterHost S su.Zs su.Vout su.Eout sph .crosscap
  /-- The level cycles of `sph` are those of `su.cyc`. -/
  hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩
  /-- The opening nodes of `sph` are `su.openPorts`. -/
  hports : sph.ports = su.openPorts
  /-- An edge of `G - Z` outside `Eout` meets `Vout` only at opening nodes. -/
  contact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ su.Zs →
    (S.graph.edge ⟨e, h⟩).2 ∉ su.Zs → e ∉ su.Eout →
    ((S.graph.edge ⟨e, h⟩).1 ∈ su.Vout → (S.graph.edge ⟨e, h⟩).1 ∈ sph.ports) ∧
    ((S.graph.edge ⟨e, h⟩).2 ∈ su.Vout → (S.graph.edge ⟨e, h⟩).2 ∈ sph.ports)
  /-- Nodes and cell vertices of `sph` miss `su.Zs`. -/
  sph_Z : (∀ v, sph.M.IsNode v → v ∉ su.Zs) ∧ (∀ c ∈ sph.cells, ∀ v ∈ c.verts, v ∉ su.Zs)
  /-- Cells of `sph` miss `su.Eout`. -/
  cells_Eout : ∀ c ∈ sph.cells, ∀ e ∈ c.edges, e ∉ su.Eout
  /-- `su.Vout` meets `sph` only at opening nodes. -/
  Vout_meet : ∀ v ∈ su.Vout, (sph.M.IsNode v ∨ ∃ c ∈ sph.cells, v ∈ c.verts) → v ∈ sph.ports
  /-- Society vertices miss `su.Vout` and the top closed inside. -/
  sites_out : ∀ v ∈ S.sites, v ∉ su.Vout ∧ v ∉ sph.insideV (BandSphere.top n)
  /-- Enclosure of level cycles `i < 3n`. -/
  enclose : ∀ (i : Fin (3 * n + 2)), i.1 < 3 * n →
    (∀ v ∈ sph.insideV i, v ∈ (T.ringInner hR arcChoice hN
      ⟨c.1 + Wall.lemma106L p + 1 + i.1 + 2, by
        have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts) ∧
    ∀ e ∈ sph.insideE i, e ∈ (T.ringInner hR arcChoice hN
      ⟨c.1 + Wall.lemma106L p + 1 + i.1 + 2, by
        have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).edges
  /-- Enclosure of the outstanding graph inside `C (g + 2)`. -/
  enclose_out :
    (∀ v ∈ su.Vout, v ∈ (T.ringInner hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1 + 2, by
      have := bandStep_g_room hn hc; wr_omega⟩).verts) ∧
    ∀ e ∈ su.Eout, e ∈ (T.ringInner hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1 + 2, by
      have := bandStep_g_room hn hc; wr_omega⟩).edges
  /-- The middle paths miss `su.Vout`. -/
  mid_Vout : ∀ t : Fin n,
    ∀ v ∈ (L.getD (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩).1 ⟨[], []⟩).verts, v ∉ su.Vout
  /-- The middle paths miss the top closed inside. -/
  mid_inside : ∀ t : Fin n,
    ∀ v ∈ (L.getD (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩).1 ⟨[], []⟩).verts,
      v ∉ sph.insideV (BandSphere.top n)
  /-- The nodes of the top trace on the gap radial paths appear in gap order along `sph.topList`. -/
  top_order : ∀ w : Fin (nG ⟨0, by decide⟩) → ℕ,
    (∀ k, w k ∈ ((P (gap ⟨0, by decide⟩ k)).subpath 0 (su.cyc.fg2 k)).verts ∧
      w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
    (List.ofFn w).Sublist sph.topList

set_option maxHeartbeats 2000000 in
/-- **The sphere data of a crosscap band, at given level cycles, sphere, radial paths, and host**
(Lemma 10.7). Every given object sits definitionally in its field of the returned
`BandSphereData`. -/
def letterCrossData_of_given {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    {r : ℕ} (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K) {L : List Path}
    (hlink : IsRayLinkage S P (bandRayPairs (.letter .crosscap) r blk) L
      (T.ringOuter hR arcChoice hN c))
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (G : LetterCrossGiven hn T hR arcChoice hs hN P c hc blk L nG gap su) :
    BandSphereData wallBandStepD p n T hR arcChoice hN P c.1 (.letter .crosscap) r blk L []
      [] nG gap := by
  have h01 : ∀ o : Fin (BandKind.letter .crosscap).openings, o = ⟨0, by decide⟩ := fun o =>
    Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
  have hcut_le : ∀ k, G.rays.cut ⟨0, by decide⟩ k ≤ su.cyc.fg2 k := by
    intro k
    by_contra hlt
    exact (G.rays.cut_opening ⟨0, by decide⟩ k).2.2 _ (by wr_omega) ⟨0, by decide⟩
      (G.hports ▸ su.fg2_port k)
  exact letterBandData_of_parts .crosscap ⟨0, by decide⟩ hn T hR arcChoice hs hN P c hc blk L nG gap
    su.Zs su.prep.hZ1_card su.prep.hZ1_sub su.Vout su.Eout
    (fun v hv => ⟨hv.1, hv.2.1⟩) (fun e he => let ⟨h, h1, h2, _⟩ := he; ⟨h, h1, h2⟩)
    G.sph G.rays G.H G.contact
    (fun v hv => by
      have hnode : G.sph.M.IsNode v := by
        obtain ⟨y, hy, pos, hpos, hlt, hlab⟩ := G.sph.ports_app
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact ⟨_, hlab ⟨i, hi⟩⟩
      exact ⟨G.sph.nodes_lt v hnode, G.sph_Z.1 v hnode, Or.inr (G.hports ▸ hv)⟩)
    G.sph_Z G.cells_Eout G.Vout_meet G.sites_out
    (fun i v hv => by
      rw [G.hD i] at hv
      have hring : ∀ (Q : Path), (∀ w ∈ Q.verts, w ∈ (C ⟨c.1 + Wall.lemma106L p + 1 + 1 + i.1, by
          have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts) → v ∈ Q.verts →
          v ∈ (C ⟨c.1 + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts := by
        intro Q hQ hvQ
        have e : (⟨c.1 + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ : Fin s) =
            ⟨c.1 + Wall.lemma106L p + 1 + 1 + i.1, by
              have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
        rw [e]; exact hQ v hvQ
      have hrail : ∀ (l : Fin (3 * n + 3)) (k : Fin (8 * n)),
          v ∈ (letterMid (P (letterBlkX blk (su.ext.sel k))) (su.cyc.ax l k)
            (su.ext.bX0 (su.ext.sel k)) (su.ext.rc.emb.pushPath (su.ext.st.rails k))
            (P (letterBlkY blk (su.ext.sel k))) (su.cyc.ay l k)
            (su.ext.bY0 (su.ext.sel k))).verts → ∃ Q ∈ L, v ∈ Q.verts := by
        intro l k hvm
        have hfull : v ∈ (L.getD (su.ext.sel k).1 ⟨[], []⟩).verts :=
          (su.prep.hfull_verts k v).mp (letterMid_mem_full (su.cyc.hax l k).le
            (Nat.lt_of_succ_lt (su.ext.hbX0 _)) (su.cyc.hay l k).le hvm)
        exact ⟨_, letter_getD_mem_of_vert hfull, hfull⟩
      rcases (su.cyc.hD_verts _ v).mp hv with h | h | h | h
      · exact Or.inr (hrail _ _ h)
      · exact Or.inl (hring _ (su.cyc.harcG _).2.2.2.2.1 h)
      · exact Or.inr (hrail _ _ h)
      · exact Or.inl (hring _ (su.cyc.harcW _).2.2.2.2.1 h))
    G.enclose G.enclose_out
    (fun _ t => su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩)
    (fun _ a b hab => su.ext.hsel_mono (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; wr_omega)))
    (fun φ t => by
      have hφ : φ.1 = 0 := Nat.lt_one_iff.mp (φ.2 : φ.1 < 1)
      have hpath : letterPath L r φ.1 (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩).1 =
          L.getD (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩).1 ⟨[], []⟩ := by
        simp [letterPath, hφ]
      rw [hpath]
      refine ⟨fun v hv => ⟨su.prep.hfull_miss_Z1 _ v hv, G.mid_Vout t v hv, fun o =>
        ⟨G.mid_inside t v hv, fun k' hk' => ?_⟩⟩, fun e he hE => ?_⟩
      · obtain rfl := h01 o
        obtain ⟨q, -, hq, hqlt, rfl⟩ :=
          (Path.mem_subpath_verts_iff (Nat.zero_le _) (G.rays.join_lt_cut _ k').2 _).mp hk'
        have hoff := su.gapPre_off_rail k' (hq.trans (hcut_le k')) ⟨3 * n + 4 + t.1, by wr_omega⟩
        rw [List.getD_eq_getElem _ _ hqlt] at hoff
        exact hoff hv
      · obtain ⟨h, h1, -, -⟩ := hE
        by_cases hlt : (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩).1 < L.length
        · have hQ := (hlink.2.1.2.1 _ (by rw [← hlink.2.1.1]; exact hlt)).1
          exact G.mid_Vout t _ (letter_edge_end_mem hQ he h).1 h1
        · rw [List.getD_eq_default _ _ (by wr_omega)] at he; simp at he)
    (fun w hw => G.top_order w fun k => by
      obtain ⟨h1, h2, h3⟩ := hw k
      refine ⟨?_, by simpa [G.hD, BandSphere.top] using h2, h3⟩
      obtain ⟨q, hq1, hq2, hqlt, hwq⟩ :=
        (Path.mem_subpath_verts_iff ((G.rays.enter_le _ k).trans (G.rays.join_lt_cut _ k).1.le)
          (G.rays.join_lt_cut _ k).2 _).mp h1
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (su.cyc.hfg2 k) _).mpr
        ⟨q, Nat.zero_le _, hq2.trans (hcut_le k), hqlt, hwq⟩)

/-! ## 4. Building `LetterCrossGiven` from a cycle isomorphism or equality -/

theorem nodeMapIso_ofEq_equiv_heq {M₁ M₂ : NodeMap} (h : M₁ = M₂) (x : Fin M₁.F) :
    HEq ((NodeMapIso.ofEq h).e x) x := by
  subst h; rfl

theorem nodeMapIso_ofEq_cellRefinement_heq {M₁ M₂ : NodeMap} (h : M₁ = M₂) {c : Cell}
    (r : CellRefinement M₁ c) :
    HEq ((NodeMapIso.ofEq h).cellRefinement r) r := by
  subst h; cases r; rfl

theorem nodeMapIso_ofEq_refs_heq {M₁ M₂ : NodeMap} (h : M₁ = M₂) {cs : List Cell}
    (refs : (k : Fin cs.length) → CellRefinement M₁ cs[k]) :
    HEq (fun k : Fin cs.length => (NodeMapIso.ofEq h).cellRefinement (refs k)) refs := by
  refine Function.hfunext rfl fun a b hab => ?_
  cases hab
  exact nodeMapIso_ofEq_cellRefinement_heq h (refs a)

/-- Build `LetterCrossGiven` from a given sphere `sph` isomorphic (`NodeMapIso`) to the child
sphere of a piece cycle `X`, given radial paths `rays`, and given host `H : LetterHost ...`, using
`LetterCrossEncloseStatement` and `letterCrossInput`. -/
noncomputable def LetterCrossGiven.ofRingIso (hEnc : LetterCrossEncloseStatement) {p n : ℕ} (hn : 10 ≤ n)
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : Fin s)
    (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (e : NodeMapIso sph.M X.toChordRing.toRing.fin.A)
    (hfo : e.e sph.fOpen = X.toChordRing.toRing.fo)
    (hft : e.e sph.fOut = X.toChordRing.toRing.ft)
    (hcells : sph.cells = X.toChordRing.cells)
    (hrefs : HEq (fun k : Fin sph.cells.length => e.cellRefinement (sph.refs k))
      X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts)
    (htop : ∀ w : Fin (nG ⟨0, by decide⟩) → ℕ,
      (∀ k, w k ∈ ((P (gap ⟨0, by decide⟩ k)).subpath 0 (su.cyc.fg2 k)).verts ∧
        w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList)
    (rays : LetterCrossRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph)
    (H : LetterHost S su.Zs su.Vout su.Eout sph .crosscap) :
    LetterCrossGiven hn T hR arcChoice hs hN P c hc blk L nG gap su := by
  let sph' := sph.transportIso e
  have hM' : sph'.M = X.toChordRing.toRing.fin.A := rfl
  have hfo' : HEq sph'.fOpen X.toChordRing.toRing.fo := heq_of_eq hfo
  have hft' : HEq sph'.fOut X.toChordRing.toRing.ft := heq_of_eq hft
  have hcells' : sph'.cells = X.toChordRing.cells := hcells
  have hrefs' : HEq sph'.refs X.toChordRing.cellRefs := hrefs
  have hEnc' := hEnc T hR arcChoice hn hs hN hc _ _ _ _ _ su ch X sph' hM' hfo' hft' hcells'
    hrefs' hD hports
  have hInp' := letterCrossInput T hR arcChoice hn hs hN hc _ _ _ _ _ su ch X sph' hM' hfo' hft'
    hcells' hrefs' hD hports hEnc'.2.1
  have hnodeZ : ∀ v, sph.M.IsNode v → v ∉ su.Zs := by
    intro v hv
    obtain ⟨inp⟩ := hInp'.1
    apply inp.src_Z
    rcases inp.sph_isNode_imp ((e.isNode_iff v).mpr hv) with h | h | h | h
    · exact Or.inl (Or.inl (inp.W1.node_of_piece h))
    · exact Or.inr (Or.inl (inp.S1.node_of_piece h))
    · exact Or.inl (Or.inl (inp.W2.node_of_piece h))
    · exact Or.inr (Or.inl (inp.S2.node_of_piece h))
  have hcellZ : ∀ c ∈ sph.cells, ∀ v ∈ c.verts, v ∉ su.Zs := by
    intro c hc' v hv
    obtain ⟨inp⟩ := hInp'.1
    apply inp.src_Z
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc'
    rcases inp.sph_cell_src ⟨t, ht⟩ with ⟨k, -, hk⟩ | ⟨k, -, hk⟩
    · exact Or.inl (Or.inr ⟨_, hk ▸ List.getElem_mem _, hv⟩)
    · exact Or.inr (Or.inr ⟨_, hk ▸ List.getElem_mem _, hv⟩)
  exact {
    sph := sph
    rays := rays
    H := H
    hD := hD
    hports := hports
    contact := fun ed h hz1 hz2 he => by
      obtain ⟨inp⟩ := hInp'.1
      have hsrc : ∀ v, (v = (S.graph.edge ⟨ed, h⟩).1 ∨ v = (S.graph.edge ⟨ed, h⟩).2) →
          inp.Ma.HasVert v ∨ inp.Mr.HasVert v := by
        intro v hv
        rcases inp.cover_E ed h hz1 hz2 he with ⟨c', hc', hec⟩ | ⟨c', hc', hec⟩
        · obtain ⟨_, h1, h2⟩ := inp.Ma.cell_edges c' hc' ed hec
          exact Or.inl (Or.inr ⟨c', hc', by rcases hv with rfl | rfl <;> assumption⟩)
        · obtain ⟨_, h1, h2⟩ := inp.Mr.cell_edges c' hc' ed hec
          exact Or.inr (Or.inr ⟨c', hc', by rcases hv with rfl | rfl <;> assumption⟩)
      exact ⟨fun hv => inp.Vout_src _ hv (hsrc _ (Or.inl rfl)),
        fun hv => inp.Vout_src _ hv (hsrc _ (Or.inr rfl))⟩
    sph_Z := ⟨hnodeZ, hcellZ⟩
    cells_Eout := fun c' hc' ed hed => by
      obtain ⟨inp⟩ := hInp'.1
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc'
      exact inp.src_Eout _ (by
        rcases inp.sph_cell_src ⟨t, ht⟩ with ⟨k, -, hk⟩ | ⟨k, -, hk⟩
        · exact List.mem_append_left _ (hk ▸ List.getElem_mem _)
        · exact List.mem_append_right _ (hk ▸ List.getElem_mem _)) ed hed
    Vout_meet := fun v hv hmeet => by
      obtain ⟨inp⟩ := hInp'.1
      refine inp.Vout_sph v hv ?_
      rcases hmeet with hnode | hcell
      · exact Or.inl ((e.isNode_iff v).mpr hnode)
      · exact Or.inr hcell
    sites_out := fun v hv => by
      obtain ⟨inp⟩ := hInp'.1
      obtain ⟨h1, h2⟩ := inp.sites_out v hv
      exact ⟨h1, by rw [← BandSphere.transportIso_insideV sph e]; exact h2⟩
    enclose := fun i hi => by
      obtain ⟨hV, hE⟩ := hEnc'.1 i hi
      rw [BandSphere.transportIso_insideV] at hV
      rw [BandSphere.transportIso_insideE] at hE
      exact ⟨hV, hE⟩
    enclose_out := hInp'.2.1
    mid_Vout := hInp'.2.2
    mid_inside := fun t v hv => by
      rw [← BandSphere.transportIso_insideV sph e]
      exact hEnc'.2.2 t v hv
    top_order := htop }

/-- Special case of `LetterCrossGiven.ofRingIso` when `sph.M = X.toChordRing.toRing.fin.A`. -/
noncomputable def LetterCrossGiven.ofRing (hEnc : LetterCrossEncloseStatement) {p n : ℕ} (hn : 10 ≤ n)
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : Fin s)
    (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hM : sph.M = X.toChordRing.toRing.fin.A)
    (hfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hcells : sph.cells = X.toChordRing.cells)
    (hrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts)
    (htop : ∀ w : Fin (nG ⟨0, by decide⟩) → ℕ,
      (∀ k, w k ∈ ((P (gap ⟨0, by decide⟩ k)).subpath 0 (su.cyc.fg2 k)).verts ∧
        w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList)
    (rays : LetterCrossRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph)
    (H : LetterHost S su.Zs su.Vout su.Eout sph .crosscap) :
    LetterCrossGiven hn T hR arcChoice hs hN P c hc blk L nG gap su :=
  LetterCrossGiven.ofRingIso hEnc hn T hR arcChoice hs hN P c hc blk L nG gap su ch X sph
    (NodeMapIso.ofEq hM)
    (eq_of_heq ((nodeMapIso_ofEq_equiv_heq hM sph.fOpen).trans hfo))
    (eq_of_heq ((nodeMapIso_ofEq_equiv_heq hM sph.fOut).trans hft))
    hcells
    ((nodeMapIso_ofEq_refs_heq hM sph.refs).trans hrefs)
    hD hports htop rays H

/-- Obtain `LetterCrossRaysData` for a sphere `sph` isomorphic (`NodeMapIso`) to a piece cycle `X`,
using `crossRays_of_annulusNodes` and `LetterCrossRaysData.transportIsoBack`. -/
theorem letterCrossRaysData_of_ringIso {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (hP : T.IsRays hR arcChoice hN hs P) (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    {mP : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc P_paths radX₀ radY₀ Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (e : NodeMapIso sph.M X.toChordRing.toRing.fin.A)
    (hfo : e.e sph.fOpen = X.toChordRing.toRing.fo)
    (hft : e.e sph.fOut = X.toChordRing.toRing.ft)
    (hcells : sph.cells = X.toChordRing.cells)
    (hrefs : HEq (fun k : Fin sph.cells.length => e.cellRefinement (sph.refs k))
      X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts) :
    Nonempty (LetterCrossRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph) := by
  let sph' := sph.transportIso e
  obtain ⟨cut, join, enter, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    crossRays_of_annulusNodes T hR arcChoice hn hs hN hc P hP nG gap hgap P_paths radX₀ radY₀
      su ch X sph' rfl (heq_of_eq hfo) (heq_of_eq hft) hcells hrefs hD hports su.Zs
      (fun z hz => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; exact ⟨u, hu, rfl⟩)
      su.ext.hM_out_node
  exact ⟨LetterCrossRaysData.transportIsoBack e
    ⟨cut, join, enter, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

end

end MinorDecomp
