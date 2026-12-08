module

public import MinorDecomp.Nest.Lemma107BandHost
import MinorDecomp.Wram.FastArithHook

/-!
# The rendition `B` of an assignment

For an assignment at level `m`, the rendition `B` of `S - Z - Z₂` is the host
with new contents in its vortex cells (`hostFill`). The vortex cell of `o` gets the vortex of `o`
outside the inner region, and the part of the region assigned to `o` (`holeV`, `holeE`). The
part of the region assigned to no opening goes to a new cell with no terminals.

The conditions of `hostFill` hold for these reasons.

* The host misses the inner region. The region is the outstanding graph and the closed insides
  below the top level, and these are in the vortices off the top traces
  (`regV_not_host`, `regE_not_hostE`).
* An edge that is not in the region but has an end in the region has that end on the boundary cycle
  of an opening (`cross_rim`). The boundary cycle gets its own opening and is not deleted, so an
  edge of the vortex of `o` has its ends in the hole of `o`.
* The vortices of different openings are disjoint, since their closed top insides are.
-/

namespace MinorDecomp

public section

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-! ## The region and the boundary cycles read from the spheres -/

/-- The vertices of the inner region at level `m` (`BandPicture.regionV`). -/
@[expose] def regV (m : ℕ) : Set ℕ :=
  d.Vout ∪ {v | ∃ o, ∃ h : m - 1 < 3 * n + 2, 0 < m ∧ v ∈ (d.sph o).insideV ⟨m - 1, h⟩}

/-- The edges of the inner region at level `m` (`BandPicture.regionE`). -/
@[expose] def regE (m : ℕ) : Set ℕ :=
  d.Eout ∪ {e | ∃ o, ∃ h : m - 1 < 3 * n + 2, 0 < m ∧ e ∈ (d.sph o).insideE ⟨m - 1, h⟩}

/-- The boundary cycle of opening `o` at level `m` (`BandPicture.rim`). -/
@[expose] def rimS (m : ℕ) (o : Fin κ.openings) : Set ℕ :=
  if m = 0 then {v | v ∈ (d.sph o).ports}
  else {v | ∃ h : m - 1 < 3 * n + 2, v ∈ ((d.sph o).D ⟨m - 1, h⟩).verts}

/-- An assignment at level `m` (`BandPicture.IsAssignment`), read from the spheres. -/
@[expose] def IsAssign (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings)) : Prop :=
  (∀ z ∈ Z₂, z ∈ d.regV m ∧ ∀ o, z ∉ d.rimS m o) ∧
  (∀ o, ∀ v ∈ d.rimS m o, side v = some o) ∧
  ∀ e ∈ d.regE m, ∀ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ →
    (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ → side (S.graph.edge ⟨e, h⟩).1 = side (S.graph.edge ⟨e, h⟩).2

/-- The vertices of the vortex cell of `o` after the assignment. -/
@[expose] def holeV (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings))
    (o : Fin κ.openings) : Set ℕ :=
  {v | (v ∈ (d.sph o).coreV ∧ v ∉ d.regV m) ∨ (v ∈ d.regV m ∧ v ∉ Z₂ ∧ side v = some o)}

/-- The edges of the vortex cell of `o` after the assignment. -/
@[expose] def holeE (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings))
    (o : Fin κ.openings) : Set ℕ :=
  {e | (e ∈ (d.sph o).coreE ∧ e ∉ d.regE m) ∨
    (e ∈ d.regE m ∧ ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ ∧
      (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ ∧ side (S.graph.edge ⟨e, h⟩).1 = some o)}

theorem isAssignment_iff {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) (m : ℕ)
    (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings)) :
    (d.toPicture hP).IsAssignment m Z₂ side ↔ d.IsAssign m Z₂ side := Iff.rfl

/-! ## Facts about the region -/

theorem regV_lt_Z {m v : ℕ} (hv : v ∈ d.regV m) : v < S.graph.n ∧ v ∉ d.Z := by
  rcases hv with hv | ⟨o, _, _, hv⟩
  · exact d.Vout_sub v hv
  · exact ⟨(d.sph o).insideV_lt hv, d.inside_not_Z hv⟩

theorem regE_ends {m e : ℕ} (he : e ∈ d.regE m) :
    ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ d.regV m ∧
      (S.graph.edge ⟨e, h⟩).2 ∈ d.regV m := by
  rcases he with he | ⟨o, h, hm, he⟩
  · obtain ⟨h', h1, h2⟩ := d.Eout_sub e he
    exact ⟨h', Or.inl h1, Or.inl h2⟩
  · obtain ⟨h', h1, h2⟩ := (d.sph o).insideE_ends he
    exact ⟨h', Or.inr ⟨o, h, hm, h1⟩, Or.inr ⟨o, h, hm, h2⟩⟩

/-- Below the top level, the level `m - 1` is below the top. -/
theorem lt_top_of_le {m : ℕ} (hm : m ≤ 3 * n) (h : m - 1 < 3 * n + 2) :
    (⟨m - 1, h⟩ : Fin (3 * n + 2)) < BandSphere.top n := by
  show m - 1 < 3 * n + 1
  wr_omega

/-- The host misses the region. -/
theorem regV_not_host {m v : ℕ} (hm : m ≤ 3 * n) (hv : v ∈ d.regV m) :
    v ∉ bandHostV S.graph d.Z d.Vout d.sph := by
  rintro ⟨_, _, hVout, hcore⟩
  rcases hv with hv | ⟨o, h, _, hv⟩
  · exact hVout hv
  · have hlt := lt_top_of_le hm h
    exact (d.sph o).insideV_off hlt hv
      ((d.sph o).mem_D_of_mem_topList (hcore o ((d.sph o).insideV_sub_coreV hlt hv)))

theorem regE_not_hostE {m e : ℕ} (hm : m ≤ 3 * n) (he : e ∈ d.regE m) :
    e ∉ bandHostE S.graph d.Z d.Eout d.sph := by
  rintro ⟨_, _, _, hEout, hcore⟩
  rcases he with he | ⟨o, h, _, he⟩
  · exact hEout he
  · exact hcore o ((d.sph o).insideE_sub_coreE (lt_top_of_le hm h) he)

/-- The boundary cycle of `o` lies in the closed top inside of `o`. -/
theorem rimS_inside {m : ℕ} {o : Fin κ.openings} {v : ℕ} (hv : v ∈ d.rimS m o) :
    v ∈ (d.sph o).insideV (BandSphere.top n) := by
  unfold rimS at hv
  split_ifs at hv with hm
  · exact (d.sph o).insideV_mono (BandSphere.le_top _) ((d.sph o).ports_insideV hv)
  · obtain ⟨h, hv⟩ := hv
    exact (d.sph o).insideV_mono (BandSphere.le_top _) ((d.sph o).mem_insideV_of_D hv)

/-- **An edge leaves the region only at a boundary cycle.** -/
theorem cross_rim {m : ℕ} (hm : m ≤ 3 * n) {e : ℕ} (h : e < S.graph.m)
    (hz1 : (S.graph.edge ⟨e, h⟩).1 ∉ d.Z) (hz2 : (S.graph.edge ⟨e, h⟩).2 ∉ d.Z)
    (he : e ∉ d.regE m) {a b : ℕ}
    (hab : a = (S.graph.edge ⟨e, h⟩).1 ∧ b = (S.graph.edge ⟨e, h⟩).2 ∨
      a = (S.graph.edge ⟨e, h⟩).2 ∧ b = (S.graph.edge ⟨e, h⟩).1)
    (ha : a ∈ d.regV m) : ∃ o, a ∈ d.rimS m o := by
  have hEout : e ∉ d.Eout := fun h' => he (Or.inl h')
  have hport : a ∈ d.Vout → ∃ o, a ∈ (d.sph o).ports := by
    intro haV
    have hc := d.contact e h hz1 hz2 hEout
    rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hc.1 haV
    · exact hc.2 haV
  by_cases hm0 : m = 0
  · subst hm0
    rcases ha with haV | ⟨_, _, h0, _⟩
    · obtain ⟨o, hp⟩ := hport haV
      refine ⟨o, ?_⟩
      unfold rimS
      rw [if_pos rfl]
      exact hp
    · exact absurd h0 (lt_irrefl 0)
  have hi : m - 1 < 3 * n + 2 := by wr_omega
  -- a vertex of the strict inside of level `m - 1` would put `e` in the region
  have hstrict : ∀ o, a ∈ (d.sph o).insideV ⟨m - 1, hi⟩ →
      a ∉ ((d.sph o).D ⟨m - 1, hi⟩).verts → False := by
    intro o hai haD
    rcases (d.separate_of ⟨m - 1, hi⟩ e h hz1 hz2 a b hab o hai haD).2 with he' | he'
    · exact he (Or.inr ⟨o, hi, by wr_omega, he'⟩)
    · exact hEout he'
  have hrim : ∀ o, a ∈ ((d.sph o).D ⟨m - 1, hi⟩).verts → a ∈ d.rimS m o := by
    intro o haD
    unfold rimS
    rw [if_neg hm0]
    exact ⟨hi, haD⟩
  rcases ha with haV | ⟨o, h', _, hai⟩
  · obtain ⟨o, hp⟩ := hport haV
    exact (hstrict o ((d.sph o).insideV_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
      ((d.sph o).ports_insideV hp)) ((d.sph o).ports_off_D hp _)).elim
  · by_cases haD : a ∈ ((d.sph o).D ⟨m - 1, hi⟩).verts
    · exact ⟨o, hrim o haD⟩
    · exact (hstrict o hai haD).elim

/-! ## Facts about the vortices -/

/-- The nodes of the top trace are in the vortex. -/
theorem topList_coreV {o : Fin κ.openings} {v : ℕ} (hv : v ∈ (d.sph o).topList) :
    v ∈ (d.sph o).coreV := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  obtain ⟨w, _, hl⟩ := (d.sph o).lab_of_trace hc
  refine Or.inl ⟨c, Or.inr ⟨c, hc, Map.sameEdge_refl _ _⟩, ?_⟩
  rw [hl]
  rfl

theorem coreE_ends {o : Fin κ.openings} {e : ℕ} (he : e ∈ (d.sph o).coreE) :
    ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ (d.sph o).coreV ∧
      (S.graph.edge ⟨e, h⟩).2 ∈ (d.sph o).coreV := by
  obtain ⟨k, hk, hek⟩ := he
  obtain ⟨h, h1, h2⟩ := (d.sph o).cell_edges _ (List.getElem_mem k.2) e hek
  exact ⟨h, Or.inr ⟨k, hk, h1⟩, Or.inr ⟨k, hk, h2⟩⟩

theorem coreV_disj {o o' : Fin κ.openings} (hoo : o ≠ o') {v : ℕ} (h₁ : v ∈ (d.sph o).coreV)
    (h₂ : v ∈ (d.sph o').coreV) : False :=
  d.inside_disj hoo (BandSphere.top n) (BandSphere.top n) ((d.sph o).coreV_sub_insideV h₁)
    ((d.sph o').coreV_sub_insideV h₂)

/-- The nodes of the top trace are off the region. -/
theorem topList_not_regV {m : ℕ} (hm : m ≤ 3 * n) {o : Fin κ.openings} {v : ℕ}
    (hv : v ∈ (d.sph o).topList) : v ∉ d.regV m := by
  have hD := (d.sph o).mem_D_of_mem_topList hv
  rintro (hV | ⟨o', h, _, hv'⟩)
  · exact (d.sph o).ports_off_D (d.Vout_inside hV ((d.sph o).mem_insideV_of_D hD)) _ hD
  · by_cases hoo : o' = o
    · subst hoo
      exact (d.sph o').insideV_off (lt_top_of_le hm h) hv' hD
    · exact d.inside_disj hoo _ _ hv' ((d.sph o).mem_insideV_of_D hD)

/-- An end of a vortex edge outside the region is in the hole. -/
theorem core_end_hole {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) {o : Fin κ.openings}
    {e : ℕ} (he : e ∈ (d.sph o).coreE) (heR : e ∉ d.regE m) (h : e < S.graph.m) {a b : ℕ}
    (hab : a = (S.graph.edge ⟨e, h⟩).1 ∧ b = (S.graph.edge ⟨e, h⟩).2 ∨
      a = (S.graph.edge ⟨e, h⟩).2 ∧ b = (S.graph.edge ⟨e, h⟩).1) :
    a ∈ d.holeV m Z₂ side o ∧ a ∉ Z₂ := by
  obtain ⟨_, h1, h2⟩ := d.coreE_ends he
  have haC : a ∈ (d.sph o).coreV := by
    rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h1
    · exact h2
  by_cases haR : a ∈ d.regV m
  · have hz : ∀ x ∈ (d.sph o).coreV, x ∉ d.Z := fun x hx =>
      d.inside_not_Z ((d.sph o).coreV_sub_insideV hx)
    obtain ⟨o', hrim⟩ := d.cross_rim hm h (hz _ h1) (hz _ h2) heR hab haR
    have hoo : o' = o := by
      by_contra hoo
      exact d.inside_disj hoo _ _ (d.rimS_inside hrim) ((d.sph o).coreV_sub_insideV haC)
    subst hoo
    have hZ₂ : a ∉ Z₂ := fun hz => (hA.1 a hz).2 o' hrim
    exact ⟨Or.inr ⟨haR, hZ₂, hA.2.1 o' a hrim⟩, hZ₂⟩
  · exact ⟨Or.inl ⟨haC, haR⟩, fun hz => haR (hA.1 a hz).1⟩

/-! ## The rendition `B` -/

/-- **The rendition `B` of an assignment**: the host with the vortex cells
filled by `holeV` and `holeE`. -/
theorem holesFill {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) :
    Nonempty (HostFillOut S.graph {v | v < S.graph.n ∧ v ∉ d.Z ∪ Z₂}
      {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ d.Z ∪ Z₂ ∧
        (S.graph.edge ⟨j, h⟩).2 ∉ d.Z ∪ Z₂}
      S.sites d.host d.hole (d.holeV m Z₂ side) (d.holeE m Z₂ side)) := by
  classical
  obtain ⟨_, _, _, hcellP, _, _, hcellE, hcovE, _, _, _⟩ := d.host_rend
  have hZ₂R : ∀ z ∈ Z₂, z ∈ d.regV m := fun z hz => (hA.1 z hz).1
  have hcoreZ : ∀ o, ∀ x ∈ (d.sph o).coreV, x ∉ d.Z := fun o x hx =>
    d.inside_not_Z ((d.sph o).coreV_sub_insideV hx)
  have hcoreN : ∀ o, ∀ x ∈ (d.sph o).coreV, x < S.graph.n := fun o x hx =>
    (d.sph o).insideV_lt ((d.sph o).coreV_sub_insideV hx)
  -- the vertices of the host are off the region
  have hhostV : ∀ v ∈ bandHostV S.graph d.Z d.Vout d.sph, v ∉ d.regV m := fun v hv hR =>
    d.regV_not_host hm hR hv
  have hholePorts : ∀ o v, v ∈ d.host.cells[d.hole o].ports ↔ v ∈ (d.sph o).topList := by
    intro o v
    rw [d.hole_ports o]
    split_ifs
    · exact List.mem_reverse
    · exact Iff.rfl
  refine hostFill d.host_rend d.hole d.hole_inj d.hole_edges d.host_ordinary d.hole_disj
    (d.holeV m Z₂ side) (d.holeE m Z₂ side)
    {v | v ∈ d.regV m ∧ v ∉ Z₂ ∧ side v = none}
    {e | e ∈ d.regE m ∧ ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ ∧
      (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ ∧ side (S.graph.edge ⟨e, h⟩).1 = none}
    (fun v hv => hv.1) (fun e ⟨h, _⟩ => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- host vertices
    intro v hv
    refine ⟨hv.1, ?_⟩
    rw [Finset.mem_union]
    rintro (hz | hz)
    · exact hv.2.1 hz
    · exact hhostV v hv (hZ₂R v hz)
  · -- host edges
    intro e he
    obtain ⟨i, hi, _⟩ := hcovE e he
    obtain ⟨h, _, h1, h2⟩ := hcellE _ (List.getElem_mem i.2) e hi
    have hV := (hcellP _ (List.getElem_mem i.2)).2.2.1
    refine ⟨h, ?_, ?_⟩
    · rw [Finset.mem_union]
      rintro (hz | hz)
      · exact (hV _ h1).2.1 hz
      · exact hhostV _ (hV _ h1) (hZ₂R _ hz)
    · rw [Finset.mem_union]
      rintro (hz | hz)
      · exact (hV _ h2).2.1 hz
      · exact hhostV _ (hV _ h2) (hZ₂R _ hz)
  · -- hole vertices
    rintro o v (⟨hC, hR'⟩ | ⟨hR', hz, _⟩)
    · exact ⟨hcoreN o v hC, by
        rw [Finset.mem_union]
        rintro (h | h)
        · exact hcoreZ o v hC h
        · exact hR' (hZ₂R v h)⟩
    · obtain ⟨hn, hZ⟩ := d.regV_lt_Z hR'
      exact ⟨hn, by
        rw [Finset.mem_union]
        rintro (h | h)
        · exact hZ h
        · exact hz h⟩
  · -- the vertices with no opening
    rintro v ⟨hR', hz, _⟩
    obtain ⟨hn, hZ⟩ := d.regV_lt_Z hR'
    exact ⟨hn, by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hZ h
      · exact hz h⟩
  · -- the old vortex cells
    intro o v hv
    rw [d.hole_verts o] at hv
    have ht := (hholePorts o v).mp hv
    exact Or.inl ⟨d.topList_coreV ht, d.topList_not_regV hm ht⟩
  · -- a vertex of a hole in the host is a terminal
    rintro o v (⟨hC, _⟩ | ⟨hR', _, _⟩) hv0
    · exact (hholePorts o v).mpr (hv0.2.2.2 o hC)
    · exact (hhostV v hv0 hR').elim
  · -- holes are disjoint
    rintro o o' hoo v (⟨hC, hR'⟩ | ⟨hR', _, hs⟩) (⟨hC', hR''⟩ | ⟨hR'', _, hs'⟩)
    · exact d.coreV_disj hoo hC hC'
    · exact hR' hR''
    · exact hR'' hR'
    · rw [hs] at hs'
      exact hoo (Option.some.inj hs')
  · rintro v ⟨hR', _, _⟩ hv0
    exact hhostV v hv0 hR'
  · rintro v ⟨hR', _, hs⟩ o (⟨_, hR''⟩ | ⟨_, _, hs'⟩)
    · exact hR'' hR'
    · rw [hs] at hs'
      cases hs'
  · -- every vertex is covered
    rintro v ⟨hn, hvZ⟩
    rw [Finset.mem_union, not_or] at hvZ
    by_cases hR' : v ∈ d.regV m
    · rcases hs : side v with _ | o
      · exact Or.inr (Or.inr ⟨hR', hvZ.2, hs⟩)
      · exact Or.inr (Or.inl ⟨o, Or.inr ⟨hR', hvZ.2, hs⟩⟩)
    · by_cases hcore : ∃ o, v ∈ (d.sph o).coreV ∧ v ∉ (d.sph o).topList
      · obtain ⟨o, hC, _⟩ := hcore
        exact Or.inr (Or.inl ⟨o, Or.inl ⟨hC, hR'⟩⟩)
      · push Not at hcore
        exact Or.inl ⟨hn, hvZ.1, fun hV => hR' (Or.inl hV), hcore⟩
  · -- the edges of the holes
    rintro o e (⟨hC, hR'⟩ | ⟨hR', h, hz1, hz2, hs⟩)
    · obtain ⟨h, _, _⟩ := d.coreE_ends hC
      obtain ⟨ha1, hz1⟩ := d.core_end_hole hm hA hC hR' h (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨ha2, hz2⟩ := d.core_end_hole hm hA hC hR' h (Or.inr ⟨rfl, rfl⟩)
      obtain ⟨_, hc1, hc2⟩ := d.coreE_ends hC
      refine ⟨h, ⟨h, ?_, ?_⟩, ha1, ha2⟩
      · rw [Finset.mem_union]
        rintro (hz | hz)
        · exact hcoreZ o _ hc1 hz
        · exact hz1 hz
      · rw [Finset.mem_union]
        rintro (hz | hz)
        · exact hcoreZ o _ hc2 hz
        · exact hz2 hz
    · obtain ⟨h', hr1, hr2⟩ := d.regE_ends hR'
      have hs2 := (hA.2.2 e hR' h hz1 hz2).symm.trans hs
      refine ⟨h, ⟨h, ?_, ?_⟩, Or.inr ⟨hr1, hz1, hs⟩, Or.inr ⟨hr2, hz2, hs2⟩⟩
      · rw [Finset.mem_union]
        rintro (hz | hz)
        · exact (d.regV_lt_Z hr1).2 hz
        · exact hz1 hz
      · rw [Finset.mem_union]
        rintro (hz | hz)
        · exact (d.regV_lt_Z hr2).2 hz
        · exact hz2 hz
  · -- the edges with no opening
    rintro e ⟨hR', h, hz1, hz2, hs⟩
    obtain ⟨_, hr1, hr2⟩ := d.regE_ends hR'
    have hs2 := (hA.2.2 e hR' h hz1 hz2).symm.trans hs
    refine ⟨h, ⟨h, ?_, ?_⟩, ⟨hr1, hz1, hs⟩, ⟨hr2, hz2, hs2⟩⟩
    · rw [Finset.mem_union]
      rintro (hz | hz)
      · exact (d.regV_lt_Z hr1).2 hz
      · exact hz1 hz
    · rw [Finset.mem_union]
      rintro (hz | hz)
      · exact (d.regV_lt_Z hr2).2 hz
      · exact hz2 hz
  · -- hole edges are disjoint
    rintro o o' hoo e (⟨hC, hR'⟩ | ⟨hR', h, _, _, hs⟩) (⟨hC', hR''⟩ | ⟨hR'', h', _, _, hs'⟩)
    · obtain ⟨_, h1, _⟩ := d.coreE_ends hC
      obtain ⟨_, h1', _⟩ := d.coreE_ends hC'
      exact d.coreV_disj hoo h1 h1'
    · exact hR' hR''
    · exact hR'' hR'
    · rw [hs] at hs'
      exact hoo (Option.some.inj hs')
  · -- hole edges are not host edges
    rintro o e (⟨hC, _⟩ | ⟨hR', _⟩) he0
    · exact he0.2.2.2.2 o hC
    · exact d.regE_not_hostE hm hR' he0
  · rintro e ⟨hR', _⟩ he0
    exact d.regE_not_hostE hm hR' he0
  · rintro e ⟨hR', _, _, _, hs⟩ o (⟨_, hR''⟩ | ⟨_, _, _, _, hs'⟩)
    · exact hR'' hR'
    · rw [hs] at hs'
      cases hs'
  · -- every edge is covered
    rintro e ⟨h, hz1, hz2⟩
    rw [Finset.mem_union, not_or] at hz1 hz2
    by_cases hR' : e ∈ d.regE m
    · rcases hs : side (S.graph.edge ⟨e, h⟩).1 with _ | o
      · exact Or.inr (Or.inr ⟨hR', h, hz1.2, hz2.2, hs⟩)
      · exact Or.inr (Or.inl ⟨o, Or.inr ⟨hR', h, hz1.2, hz2.2, hs⟩⟩)
    · by_cases hcore : ∃ o, e ∈ (d.sph o).coreE
      · obtain ⟨o, hC⟩ := hcore
        exact Or.inr (Or.inl ⟨o, Or.inl ⟨hC, hR'⟩⟩)
      · push Not at hcore
        exact Or.inl ⟨h, hz1.1, hz2.1, fun hE => hR' (Or.inl hE), hcore⟩

end BandSphereData

end

end MinorDecomp
