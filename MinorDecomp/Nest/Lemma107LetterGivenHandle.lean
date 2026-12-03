module

public import MinorDecomp.Nest.Lemma107LetterGivenCross
public import MinorDecomp.Nest.Lemma107LetterHandleRingEx
public import MinorDecomp.Nest.Lemma107LetterHandleInput
public import MinorDecomp.Nest.Lemma107LetterHandleSetup
public import MinorDecomp.Nest.Lemma107LetterRingCells
public import MinorDecomp.Nest.Lemma107BandResult
import all MinorDecomp.Nest.Lemma107BandResult

/-!
# The sphere data of a handle band, at given level cycles, sphere, radial paths, and host

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) produces a `BandSphereData` for
one handle band from its given objects:

* `su : LetterHandleSetup ...` (carrying the restricted graph, strips, rectangles, level cycles
  `su.cyc`, and refined maps);
* `sph : BandSphere S.graph n` (the given traced child sphere, with its level-cycle traces `sph.Γ`);
* `rays : LetterHandleRaysData ... sph` (the given gap radial path indices `cut`, `join`, `enter`);
* `H : LetterHost S su.Zs su.Vout su.Eout sph .handle` (the given host rendition and hole).

## Main definitions and theorems

* `LetterHandleRaysData`: bundles the given radial path indices `cut`, `join`, `enter` and their 11
  facts for a given traced sphere `sph`, with transport along `NodeMapIso` (`transportIsoBack`) and
  uniqueness of `cut` / `join`.
* `LetterHandleGiven`: bundles `sph`, `rays`, `H`, and the facts needed on `sph` (no chords, cycle,
  or host-existence statements).
* `letterHandleData_of_given`: constructs `BandSphereData` directly with every given object in its
  corresponding field (`d.Z`, `d.g`, `d.Vout`, `d.Eout`, `d.sph`, `d.cut`, `d.join`, `d.enter`,
  `d.sel`, `d.host`, `d.hole`).
* `LetterHandleGiven.ofRingIso` and `LetterHandleGiven.ofRing`: build `LetterHandleGiven` when
  `sph` is isomorphic (`NodeMapIso`) or equal to the child sphere of a piece cycle `X`, using
  `LetterHandleEncloseStatement` and `LetterHandleInputStatement`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Source and setup helpers -/

namespace LetterHandleHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

/-- A node of the traced sphere is a vertex of one of the three sources. -/
theorem sph_node {v : ℕ} (hv : sph.M.IsNode v) :
    I.Ma.HasVert v ∨ I.MA.HasVert v ∨ I.MB.HasVert v := by
  rw [I.sph_M] at hv
  obtain ⟨i, hi⟩ := I.X.node_src hv
  rw [I.X_Ms] at hi
  fin_cases i
  · exact Or.inl (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inl (Or.inl hi)
  · exact Or.inr (Or.inl (Or.inl hi))
  · exact Or.inl (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inl (Or.inl hi)
  · exact Or.inr (Or.inl (Or.inl hi))

/-- A cell of the traced sphere is a cell of one of the three sources. -/
theorem sph_cell {c : Cell} (hc : c ∈ sph.cells) :
    c ∈ I.Ma.cells ∨ c ∈ I.MA.cells ∨ c ∈ I.MB.cells := by
  rw [I.sph_cells] at hc
  obtain ⟨i, t, -, rfl⟩ := I.X.mem_cells.mp hc
  have h : (I.X.cs i)[t] ∈ I.X.cs i := List.getElem_mem _
  generalize (I.X.cs i)[t] = c at h
  rw [I.X_cs] at h
  fin_cases i
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end LetterHandleHostInput

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-- **A gap radial path misses the full paths before it reaches `Ω_g`.** -/
theorem gapPre_off_rail (φ : Fin 2) (j : Fin g) {q : ℕ} (hq : q ≤ su.cyc.fg j)
    (k : Fin (8 * n)) : (radG j).verts.getD q 0 ∉ (P_paths φ (su.ext.sel φ k)).verts := by
  intro hv
  have hqlt : q < (radG j).verts.length := lt_of_le_of_lt hq (su.cyc.hfg j)
  rw [List.getD_eq_getElem _ _ hqlt] at hv
  exact Set.disjoint_left.mp (su.cyc.hgap_miss φ k j) ((su.prep.hfull_verts φ k _).mpr hv)
    ((Path.mem_subpath_verts_iff (Nat.zero_le _) (su.cyc.hfg j) _).mpr
      ⟨q, Nat.zero_le _, hq, hqlt, rfl⟩)

/-- The first contact of a gap radial path with `Ω_g` is an opening node, in the gap `G4`. -/
theorem fg_port (j : Fin g) : (radG j).verts.getD (su.cyc.fg j) 0 ∈ su.openPorts := by
  rw [List.getD_eq_getElem _ _ (su.cyc.hfg j)]
  have h := su.prep.hG_mem_inG4 j _ (List.getElem_mem _) (su.cyc.hG_trim j).1
  simp [h]

end LetterHandleSetup

/-! ## 2. Given gap radial paths for a handle band -/

/-- **Given gap radial path indices for a handle band**, bundling `cut`, `join`, `enter` together
with the 11 facts required by `BandSphereData` for a given traced sphere `sph`. -/
structure LetterHandleRaysData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n)
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (Z : Finset ℕ) (sph : BandSphere S.graph n) where
  cut : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → ℕ
  join : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → ℕ
  enter : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → ℕ
  enter_le : ∀ o k, enter o k ≤ join o k
  join_lt_cut : ∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length
  cut_opening : ∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
    (P (gap o k)).verts.getD (cut o k) 0 ∈
      (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
    ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .handle).openings,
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

namespace LetterHandleRaysData

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {K : ℕ} {P : Fin K → Path} {nG : Fin (BandKind.letter .handle).openings → ℕ}
  {gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K}
  {Z : Finset ℕ}

/-- Transport `LetterHandleRaysData` back across `BandSphere.transportIso`, keeping the exact same
`cut`, `join`, `enter`. -/
def transportIsoBack {sph : BandSphere S.graph n} {M₂ : NodeMap} (e : NodeMapIso sph.M M₂)
    (r : LetterHandleRaysData T hR arcChoice hn hs hN hc_room P nG gap Z (sph.transportIso e)) :
    LetterHandleRaysData T hR arcChoice hn hs hN hc_room P nG gap Z sph where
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

end LetterHandleRaysData

/-! ## 3. Given sphere, radial paths, and host for a handle band -/

/-- **Given sphere, radial paths, and host of a handle band** (Lemma 10.7). Bundles the
given traced sphere `sph` (with its level cycles `sph.D` and traces `sph.Γ`), the given gap radial
path indices `rays`, the given host `H : LetterHost ...`, and the mathematical properties connecting
`sph` to the setup `su`. -/
structure LetterHandleGiven {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
      (fun k => P (gap ⟨0, by decide⟩ k))) where
  /-- The given traced child sphere. -/
  sph : BandSphere S.graph n
  /-- The given gap radial path indices `(cut, join, enter)` and their facts. -/
  rays : LetterHandleRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph
  /-- The given host rendition and vortex cell. -/
  H : LetterHost S su.Zs su.Vout su.Eout sph .handle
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
  mid_Vout : ∀ (φ : Fin 2) (t : Fin n),
    ∀ v ∈ (L.getD (φ.1 * r + (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩).1) ⟨[], []⟩).verts,
      v ∉ su.Vout
  /-- The middle paths miss the top closed inside. -/
  mid_inside : ∀ (φ : Fin 2) (t : Fin n),
    ∀ v ∈ (L.getD (φ.1 * r + (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩).1) ⟨[], []⟩).verts,
      v ∉ sph.insideV (BandSphere.top n)
  /-- The nodes of the top trace on the gap radial paths appear in gap order along `sph.topList`. -/
  top_order : ∀ w : Fin (nG ⟨0, by decide⟩) → ℕ,
    (∀ k, w k ∈ ((P (gap ⟨0, by decide⟩ k)).subpath 0 (su.cyc.fg k)).verts ∧
      w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
    (List.ofFn w).Sublist sph.topList

set_option maxHeartbeats 2000000 in
/-- **The sphere data of a handle band, at given level cycles, sphere, radial paths, and host**
(Lemma 10.7). Every given object sits definitionally in its field of the returned
`BandSphereData`. -/
def letterHandleData_of_given {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K) {L : List Path}
    (hlink : IsRayLinkage S P (bandRayPairs (.letter .handle) r blk) L
      (T.ringOuter hR arcChoice hN c))
    (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (G : LetterHandleGiven hn T hR arcChoice hs hN P c hc blk L nG gap su) :
    BandSphereData wallBandStepD p n T hR arcChoice hN P c.1 (.letter .handle) r blk L []
      [] nG gap := by
  have h01 : ∀ o : Fin (BandKind.letter .handle).openings, o = ⟨0, by decide⟩ := fun o =>
    Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
  have hcut_le : ∀ k, G.rays.cut ⟨0, by decide⟩ k ≤ su.cyc.fg k := by
    intro k
    by_contra hlt
    exact (G.rays.cut_opening ⟨0, by decide⟩ k).2.2 _ (by wr_omega) ⟨0, by decide⟩
      (G.hports ▸ su.fg_port k)
  exact {
    Z := su.Zs
    Z_card := su.prep.hZ1_card.trans (by
      have := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
      unfold wallBandStepD; wr_omega)
    Z_nonsociety := su.prep.hZ1_sub
    g := c.1 + Wall.lemma106L p + 1
    g_lt := bandStep_g_room hn hc
    crop_lt := by wr_omega
    g_le := bandStepD_ring_budget (wall_lemma106A_pos p) hn
    Vout := su.Vout
    Eout := su.Eout
    Vout_sub := fun v hv => ⟨hv.1, hv.2.1⟩
    Eout_sub := fun e he => let ⟨h, h1, h2, _⟩ := he; ⟨h, h1, h2⟩
    sph := fun _ => G.sph
    contact := fun e h hz1 hz2 he =>
      let ⟨h1, h2⟩ := G.contact e h hz1 hz2 he
      ⟨fun hv => ⟨⟨0, by decide⟩, h1 hv⟩, fun hv => ⟨⟨0, by decide⟩, h2 hv⟩⟩
    ports_Vout := fun _ v hv => by
      have hnode : G.sph.M.IsNode v := by
        obtain ⟨y, hy, pos, hpos, hlt, hlab⟩ := G.sph.ports_app
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact ⟨_, hlab ⟨i, hi⟩⟩
      exact ⟨G.sph.nodes_lt v hnode, G.sph_Z.1 v hnode, Or.inr (G.hports ▸ hv)⟩
    sph_Z := fun _ => G.sph_Z
    cells_Eout := fun _ => G.cells_Eout
    Vout_meet := fun _ => G.Vout_meet
    sites_out := fun v hv => ⟨(G.sites_out v hv).1, fun _ => (G.sites_out v hv).2⟩
    top_disj := fun o o' h => absurd ((h01 o).trans (h01 o').symm) h
    foreign := fun o o' h => absurd ((h01 o).trans (h01 o').symm) h
    Dcyc_parts := fun _ i v hv => by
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
        rw [e]
        exact hQ v hvQ
      rcases (su.cyc.hD_verts _ v).mp hv with ⟨φ, k, -, hk⟩ | ⟨Q, hQ, hvQ⟩
      · have hfull := (su.prep.hfull_verts φ k v).mp (letterMid_mem_full (su.cyc.hax _ φ k).le
          (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) (su.cyc.hay _ φ k).le hk)
        exact Or.inr ⟨_, letter_getD_mem_of_vert hfull, hfull⟩
      · exact Or.inl (hring Q (su.cyc.harc _ Q hQ).2.2.1 hvQ)
    enclose := fun _ i hi => G.enclose i hi
    enclose_out := G.enclose_out
    cut := G.rays.cut
    join := G.rays.join
    enter := G.rays.enter
    enter_le := G.rays.enter_le
    join_lt_cut := G.rays.join_lt_cut
    cut_opening := G.rays.cut_opening
    contacts := G.rays.contacts
    ray_off := G.rays.ray_off
    enter_out := G.rays.enter_out
    ray_cells := G.rays.ray_cells
    ray_orth := G.rays.ray_orth
    join_last := G.rays.join_last
    gap_order := G.rays.gap_order
    leg_outside := G.rays.leg_outside
    sel := fun φ t => su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩
    sel_mono := fun φ a b hab => su.ext.hsel_mono φ (Fin.mk_lt_mk.mpr (by
      have : a.1 < b.1 := hab; wr_omega))
    rail_avoid := fun φ t => by
      refine ⟨fun v hv => ⟨su.prep.hfull_miss_Z1 φ _ v hv, G.mid_Vout φ t v hv, fun o =>
        ⟨G.mid_inside φ t v hv, fun k' hk' => ?_⟩⟩, fun e he hE => ?_⟩
      · obtain rfl := h01 o
        obtain ⟨q, -, hq, hqlt, rfl⟩ :=
          (Path.mem_subpath_verts_iff (Nat.zero_le _) (G.rays.join_lt_cut _ k').2 _).mp hk'
        have hoff := su.gapPre_off_rail φ k' (hq.trans (hcut_le k')) ⟨3 * n + 4 + t.1, by wr_omega⟩
        rw [List.getD_eq_getElem _ _ hqlt] at hoff
        exact hoff hv
      · obtain ⟨h, h1, -, -⟩ := hE
        by_cases hlt : φ.1 * r + (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩).1 < L.length
        · have hQ := (hlink.2.1.2.1 _ (by rw [← hlink.2.1.1]; exact hlt)).1
          exact G.mid_Vout φ t _ (letter_edge_end_mem hQ he h).1 h1
        · change e ∈ (L.getD _ ⟨[], []⟩).edges at he
          rw [List.getD_eq_default _ _ (by wr_omega)] at he
          simp at he
    guard_meets := fun j hj => absurd hj (Nat.not_lt_zero _)
    host := G.H.host
    hole := fun _ => G.H.hole
    host_rend := G.H.host_rend
    host_euler := G.H.host_euler
    host_orient := G.H.host_orient
    hole_inj := fun a b _ => (h01 a).trans (h01 b).symm
    hole_disj := fun o₁ o₂ h => absurd ((h01 o₁).trans (h01 o₂).symm) h
    host_ordinary := fun i hi => G.H.host_ordinary i (hi ⟨0, by decide⟩)
    rev := fun _ => false
    hole_ports := fun _ => by simpa using G.H.hole_ports
    hole_verts := fun _ => G.H.hole_verts
    hole_edges := fun _ => G.H.hole_edges
    top_order := fun o w hw => by
      obtain rfl := h01 o
      rw [G.H.hole_ports]
      refine G.top_order w fun k => ?_
      obtain ⟨h1, h2, h3⟩ := hw k
      refine ⟨?_, by simpa [G.hD, BandSphere.top] using h2, h3⟩
      obtain ⟨q, hq1, hq2, hqlt, hwq⟩ :=
        (Path.mem_subpath_verts_iff ((G.rays.enter_le _ k).trans (G.rays.join_lt_cut _ k).1.le)
          (G.rays.join_lt_cut _ k).2 _).mp h1
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (su.cyc.hfg k) _).mpr
        ⟨q, Nat.zero_le _, hq2.trans (hcut_le k), hqlt, hwq⟩ }

/-! ## 4. Building `LetterHandleGiven` from a cycle isomorphism or equality -/

/-- Build `LetterHandleGiven` from a given sphere `sph` isomorphic (`NodeMapIso`) to the child
sphere of a piece cycle `X`, given radial paths `rays`, and given host `H : LetterHost ...`, using
`LetterHandleEncloseStatement` and `LetterHandleInputStatement`. -/
noncomputable def LetterHandleGiven.ofRingIso (hEnc : LetterHandleEncloseStatement)
    (hInp : LetterHandleInputStatement) {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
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
      (∀ k, w k ∈ ((P (gap ⟨0, by decide⟩ k)).subpath 0 (su.cyc.fg k)).verts ∧
        w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList)
    (rays : LetterHandleRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph)
    (H : LetterHost S su.Zs su.Vout su.Eout sph .handle) :
    LetterHandleGiven hn T hR arcChoice hs hN P c hc blk L nG gap su := by
  let sph' := sph.transportIso e
  have hM' : sph'.M = X.toChordRing.toRing.fin.A := rfl
  have hfo' : HEq sph'.fOpen X.toChordRing.toRing.fo := heq_of_eq hfo
  have hft' : HEq sph'.fOut X.toChordRing.toRing.ft := heq_of_eq hft
  have hcells' : sph'.cells = X.toChordRing.cells := hcells
  have hrefs' : HEq sph'.refs X.toChordRing.cellRefs := hrefs
  have hEnc' := hEnc T hR arcChoice hn hs hN hc _ _ _ _ su ch X sph' hM' hfo' hft' hcells'
    hrefs' hD hports
  have hInp' := hInp T hR arcChoice hn hs hN hc _ _ _ _ su ch X sph' hM' hfo' hft' hcells'
    hrefs' hD hports hEnc'.2.1
  have hnodeZ : ∀ v, sph.M.IsNode v → v ∉ su.Zs := by
    intro v hv
    obtain ⟨inp⟩ := hInp'.1
    exact inp.src_Z v (inp.sph_node ((e.isNode_iff v).mpr hv))
  have hcellZ : ∀ c ∈ sph.cells, ∀ v ∈ c.verts, v ∉ su.Zs := by
    intro c hc' v hv
    obtain ⟨inp⟩ := hInp'.1
    apply inp.src_Z
    rcases inp.sph_cell hc' with h | h | h
    · exact Or.inl (Or.inr ⟨c, h, hv⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨c, h, hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c, h, hv⟩))
  exact {
    sph := sph
    rays := rays
    H := H
    hD := hD
    hports := hports
    contact := fun ed h hz1 hz2 he => by
      obtain ⟨inp⟩ := hInp'.1
      have hsrc : ∀ v, (v = (S.graph.edge ⟨ed, h⟩).1 ∨ v = (S.graph.edge ⟨ed, h⟩).2) →
          inp.Ma.HasVert v ∨ inp.MA.HasVert v ∨ inp.MB.HasVert v := by
        intro v hv
        rcases inp.cover_E ed h hz1 hz2 he with ⟨c', hc', hec⟩ | ⟨c', hc', hec⟩ | ⟨c', hc', hec⟩
        · obtain ⟨_, h1, h2⟩ := inp.Ma.cell_edges c' hc' ed hec
          exact Or.inl (Or.inr ⟨c', hc', by rcases hv with rfl | rfl <;> assumption⟩)
        · obtain ⟨_, h1, h2⟩ := inp.MA.cell_edges c' hc' ed hec
          exact Or.inr (Or.inl (Or.inr ⟨c', hc', by rcases hv with rfl | rfl <;> assumption⟩))
        · obtain ⟨_, h1, h2⟩ := inp.MB.cell_edges c' hc' ed hec
          exact Or.inr (Or.inr (Or.inr ⟨c', hc', by rcases hv with rfl | rfl <;> assumption⟩))
      exact ⟨fun hv => inp.Vout_src _ hv (hsrc _ (Or.inl rfl)),
        fun hv => inp.Vout_src _ hv (hsrc _ (Or.inr rfl))⟩
    sph_Z := ⟨hnodeZ, hcellZ⟩
    cells_Eout := fun c' hc' ed hed => by
      obtain ⟨inp⟩ := hInp'.1
      exact inp.src_Eout c' (by
        rcases inp.sph_cell hc' with h | h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h) ed hed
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
    mid_inside := fun φ t v hv => by
      rw [← BandSphere.transportIso_insideV sph e]
      exact hEnc'.2.2 φ t v hv
    top_order := htop }

/-- Special case of `LetterHandleGiven.ofRingIso` when `sph.M = X.toChordRing.toRing.fin.A`. -/
noncomputable def LetterHandleGiven.ofRing (hEnc : LetterHandleEncloseStatement)
    (hInp : LetterHandleInputStatement) {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K) (L : List Path)
    (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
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
      (∀ k, w k ∈ ((P (gap ⟨0, by decide⟩ k)).subpath 0 (su.cyc.fg k)).verts ∧
        w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList)
    (rays : LetterHandleRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph)
    (H : LetterHost S su.Zs su.Vout su.Eout sph .handle) :
    LetterHandleGiven hn T hR arcChoice hs hN P c hc blk L nG gap su :=
  LetterHandleGiven.ofRingIso hEnc hInp hn T hR arcChoice hs hN P c hc blk L nG gap su ch X sph
    (NodeMapIso.ofEq hM)
    (eq_of_heq ((nodeMapIso_ofEq_equiv_heq hM sph.fOpen).trans hfo))
    (eq_of_heq ((nodeMapIso_ofEq_equiv_heq hM sph.fOut).trans hft))
    hcells
    (by
      have h1 : HEq (fun k : Fin sph.cells.length => (NodeMapIso.ofEq hM).cellRefinement (sph.refs k))
          sph.refs := by
        refine Function.hfunext rfl fun a b hab => ?_
        cases hab
        exact nodeMapIso_ofEq_cellRefinement_heq hM (sph.refs a)
      exact h1.trans hrefs)
    hD hports htop rays H

/-- Obtain `LetterHandleRaysData` for a sphere `sph` isomorphic (`NodeMapIso`) to a piece cycle `X`,
using `LetterHandleRaysStatement` and `LetterHandleRaysData.transportIsoBack`. -/
theorem letterHandleRaysData_of_ringIso (hRays : LetterHandleRaysStatement) {p n : ℕ} (hn : 10 ≤ n)
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {mP : ℕ}
    (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc P_paths radX₀ radY₀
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
    Nonempty (LetterHandleRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph) := by
  let sph' := sph.transportIso e
  obtain ⟨cut, join, enter, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    hRays T hR arcChoice hn hs hN hc P hP nG gap hgap P_paths radX₀ radY₀ su ch X sph' rfl
      (heq_of_eq hfo) (heq_of_eq hft) hcells hrefs hD hports su.Zs
      (fun z hz => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; exact ⟨u, hu, rfl⟩)
      su.ext.hM_out_node
  exact ⟨LetterHandleRaysData.transportIsoBack e
    ⟨cut, join, enter, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

end

end MinorDecomp
