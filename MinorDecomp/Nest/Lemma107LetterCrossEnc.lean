module

public import MinorDecomp.Nest.Lemma107LetterEncSrc
public import MinorDecomp.Nest.Lemma107LetterEncRing
public import MinorDecomp.Nest.Lemma107LetterSphere
public import MinorDecomp.Nest.Lemma107LetterCrossSides
public import MinorDecomp.Nest.Lemma107LetterCrossCells
public import MinorDecomp.Nest.Lemma107LetterCrossNodup
public import MinorDecomp.Nest.LetterCrossInputSrc
public import MinorDecomp.Nest.Lemma107BandLegs
import MinorDecomp.Wram.FastArithHook

/-!
# The closed insides of a crosscap band lie inside the cycles

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026) asks that the closed inside of level `i`
lies in the inner graph of the cycle `C (g + i + 2)`, for `i < 3n`, and that the society vertices
miss the top closed inside. Here we prove both for a crosscap.

Fix a level and a later cycle `C_r`. The child sphere is pasted from the two pieces `W1`, `W2` of
the refined annulus outside `C_g` and the two pieces `S1`, `S2` of the refined rectangle inside
`C_g`. We bound each part of the closed inside.

* The labels of the opening are on `Ω_g` or on the sides of the rectangle, so they are inside
  `C_g`.
* Every label and cell of the rectangle is inside `C_g`.
* In the annulus, the cycle `C_r` splits the flags into the side of the outer face, whose labels
  are outside `C_r`, and the rest, which is inside `C_r` (`letterAnn_ring`). A kept flag on the
  side of the outer face lifts to the outside of the trace (`LetterChordRing.side_piece`): the
  outer face is not kept, and the cut meets the outside of `C_r` only on the outer edge of its
  piece. So the flags on the opening side of the trace are inside `C_r`.
* The level cycle itself is inside every later cycle (`LetterCrossCycles.hD_out`).

The third part of `LetterCrossEncloseStatement`, that the middle paths miss the top closed inside,
is split off as `LetterCrossRailStatement` (`letterCrossEnclose_of_rail`).
-/

namespace MinorDecomp

@[expose] public section

/-- There is room for one more cycle past the top level. -/
theorem letterEnc_room {s p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s) :
    (c + Wall.lemma106L p + 1) + 3 * n + 4 < s := by
  have hD : Wall.lemma106L p + 16 ≤ wallBandStepD p := by
    unfold wallBandStepD bandStepD
    have := le_max_right p (Wall.lemma106L p + 8 * Wall.lemma106A p + 8)
    have := wall_lemma106A_pos p
    wr_omega
  have hmul : (Wall.lemma106L p + 16) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n hD
  have hLp : Wall.lemma106L p ≤ Wall.lemma106L p * n := Nat.le_mul_of_pos_right _ (by wr_omega)
  rw [Nat.add_mul] at hmul
  wr_omega

/-- Shared helper: a cycle inside `C_r` and disjoint from `C_r` misses the outer graph of `C_r`. -/
theorem letterEnc_D_not_outer {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (r : Fin s) {D : Cycle}
    (hD_out : Disjoint {v | v ∈ D.verts} {v | v ∈ (C r).verts} ∧
      ∀ v ∈ D.verts, v ∈ (T.ringInner hR arcChoice hN r).verts)
    {v : ℕ} (hv : v ∈ D.verts) : v ∉ (T.ringOuter hR arcChoice hN r).verts := by
  intro hvO
  have hΓ := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
  have hp := T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates r)
  have ht : v ∈ T.trackNodes (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) := by
    rw [← hp.2.2.1]
    exact ⟨hD_out.2 v hv, hvO⟩
  exact Set.disjoint_left.mp hD_out.1 hv (T.trackNodes_fullTrace_subset hR _ _ ht)

/-- Shared helper: an edge of a cycle inside `C_r` and disjoint from `C_r` is in the inner graph of `C_r`. -/
theorem letterEnc_D_edge_inner {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (r : Fin s) {D : Cycle}
    (hD_cyc : D.IsCycleIn S.graph)
    (hD_out : Disjoint {v | v ∈ D.verts} {v | v ∈ (C r).verts} ∧
      ∀ v ∈ D.verts, v ∈ (T.ringInner hR arcChoice hN r).verts)
    {e : ℕ} (he : e ∈ D.edges) : e ∈ (T.ringInner hR arcChoice hN r).edges := by
  have hΓ := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
  obtain ⟨_, hO_sub, _, _, _, hIO_E, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates r)
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨he_lt, hJD⟩ := hD_cyc.2.2.2.2.2 ⟨idx, hidx⟩
  have hun : D.edges[idx] ∈ (T.ringInner hR arcChoice hN r).edges ∪
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).edges := by
    rw [TracedMap.ringInner, hIO_E]; exact he_lt
  refine hun.resolve_right fun heO => ?_
  have h1O := (hO_sub.2 _ heO).2.1
  have hidxV : idx < D.verts.length := hD_cyc.2.1 ▸ hidx
  rw [List.getD_eq_getElem _ _ hidxV, List.getD_eq_getElem _ _ (Nat.mod_lt _ hD_cyc.1)] at hJD
  rcases hJD with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact letterEnc_D_not_outer hCyl arcChoice hN r hD_out (List.getElem_mem hidxV) (h1 ▸ h1O)
  · exact letterEnc_D_not_outer hCyl arcChoice hN r hD_out (List.getElem_mem _) (h1 ▸ h1O)

/-- Shared helper: a label of quadrilateral `i` is on its outer edge or inside `C_g`. -/
theorem letterEnc_quad_in_or_out {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {gR : Fin s}
    (rc : RingCropData T hR arcChoice hN gR) {k : ℕ} [NeZero k] (L : LetterRingLabels k)
    (hopen : ∀ j : Fin k, ∀ u, u = L.a j ∨ u ∈ L.inI j → u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts)
    (hcorner : ∀ j : Fin k, L.a j ∈ rc.Ω_g ∧ L.b j ∈ rc.Ω_g)
    (hinR : ∀ j : Fin k, ∀ u ∈ L.inR j, u ∈ rc.Ω_g)
    (i : Fin k) {u : ℕ} (hu : u ∈ L.quad i) :
    u ∈ L.inO i ∨ u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
  rcases LetterRingLabels.mem_quad.mp hu with h | h | h | h | h | h | h | h
  · exact Or.inr (hopen i _ (Or.inl h))
  · exact Or.inr (hopen i _ (Or.inr h))
  · exact Or.inr (hopen _ _ (Or.inl h))
  · exact Or.inr (letterRc_Ω_inner rc (hinR _ _ h))
  · exact Or.inr (h ▸ letterRc_Ω_inner rc (hcorner _).2)
  · exact Or.inl h
  · exact Or.inr (h ▸ letterRc_Ω_inner rc (hcorner _).2)
  · exact Or.inr (letterRc_Ω_inner rc (hinR _ _ h))

/-- Shared helper: closed inside of level `i` lies in the inner graph of `C_r`. -/
theorem letterEnc_ring_of_level {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {gR r : Fin s}
    {M : NodeMap} {fo ft : Fin M.F} {cells : List Cell} {refs : ∀ t : Fin cells.length, CellRefinement M cells[t]}
    (sph : BandSphere S.graph n) (hM : sph.M = M) (hfo : HEq sph.fOpen fo) (hft : HEq sph.fOut ft)
    (hcells : sph.cells = cells) (hrefs : HEq sph.refs refs)
    (i : Fin (3 * n + 2)) (hr : gR.1 + 1 + i.1 < r.1)
    (hD_cyc : (sph.D i).IsCycleIn S.graph)
    (hD_out : Disjoint {v | v ∈ (sph.D i).verts} {v | v ∈ (C r).verts} ∧
      ∀ v ∈ (sph.D i).verts, v ∈ (T.ringInner hR arcChoice hN r).verts)
    (hlevel : ∀ {Γ : List (Fin M.F)} {Dl : List ℕ},
      (∀ c ∈ Γ, (∃ v ∈ Dl, M.lab c = some v) ∧ ∃ v ∈ Dl, M.lab (M.t0 c) = some v) →
      ¬ M.SameFaceSide Γ fo ft → gR < r →
      (∀ v ∈ Dl, v ∉ (T.ringOuter hR arcChoice hN r).verts) →
      (∀ z, M.SameFaceSide Γ z fo → ∀ v, M.lab z = some v → v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
      ∀ t : Fin cells.length, M.SameFaceSide Γ (refs t).faceA fo →
        (∀ v ∈ cells[t].verts, v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
        ∀ e ∈ cells[t].edges, e ∈ (T.ringInner hR arcChoice hN r).edges) :
    (∀ v ∈ sph.insideV i, v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
    ∀ e ∈ sph.insideE i, e ∈ (T.ringInner hR arcChoice hN r).edges := by
  obtain ⟨Γ, hΓ, hsep, hV, hE⟩ := letterSph_inside M fo ft cells refs sph hM hfo hft hcells hrefs i
  have hgr : gR < r := Fin.lt_def.mpr (by wr_omega)
  have hDO : ∀ v ∈ (sph.D i).verts, v ∉ (T.ringOuter hR arcChoice hN r).verts := fun v hv =>
    letterEnc_D_not_outer hCyl arcChoice hN r hD_out hv
  obtain ⟨hL, hC⟩ := hlevel hΓ hsep hgr hDO
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rcases hV v hv with ⟨z, hz, hl⟩ | ⟨t, ht, hvt⟩ | hvD
    · exact hL z hz v hl
    · exact (hC t ht).1 v hvt
    · exact hD_out.2 v hvD
  · rcases hE e he with ⟨t, ht, het⟩ | heD
    · exact (hC t ht).2 e het
    · exact letterEnc_D_edge_inner hCyl arcChoice hN r hD_cyc hD_out heD

/-- Shared helper: society vertices miss the top closed inside of `sph`. -/
theorem letterEnc_sites_of_ring {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s) (sph : BandSphere S.graph n)
    (hring : ∀ (r : Fin s), c + Wall.lemma106L p + 1 + 1 + (BandSphere.top n).1 < r.1 →
      ∀ v ∈ sph.insideV (BandSphere.top n), v ∈ (T.ringInner hR arcChoice hN r).verts) :
    ∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n) := by
  intro v hv hin
  have hroom := letterEnc_room hn hc_room
  let r : Fin s := ⟨c + Wall.lemma106L p + 1 + 3 * n + 3, by wr_omega⟩
  let r' : Fin s := ⟨c + Wall.lemma106L p + 1 + 3 * n + 4, hroom⟩
  have h1 := hring r (by simp only [BandSphere.top, r]; wr_omega) v hin
  have hΓ := T.fullTrace_isCycle hR (hN.grounded r') (hN.avoids_center r')
  have hsite := (T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates r')).2.2.2.2.2.2.1 v hv
  exact (TracedMap.ringInner_not_outer T hR hCyl arcChoice hN
    (show r < r' from Fin.lt_def.mpr (by simp only [r, r']; wr_omega))).1 v h1 hsite

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## Inside `C_g` and inside a later cycle -/

/-- A vertex inside the trace of `C_g` used by the restricted graph is in the inner graph of every
later cycle (`letterRc_inner_verts`, `IsNest.fullTrace_inner_mono`). -/
theorem enc_inner {r : Fin s} (hr : su.gR ≤ r) {v : ℕ}
    (hv : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts) :
    v ∈ (T.ringInner hR arcChoice hN r).verts :=
  (hN.fullTrace_inner_mono arcChoice hr).1 (letterRc_inner_verts su.ext.rc hv)

/-- An edge inside the trace of `C_g` used by the restricted graph is in the inner graph of every
later cycle. -/
theorem enc_inner_edge {r : Fin s} (hr : su.gR ≤ r) {e : ℕ}
    (he : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    e ∈ (T.ringInner hR arcChoice hN r).edges :=
  (hN.fullTrace_inner_mono arcChoice hr).2 (letterRc_inner_edges su.ext.rc he)

/-- A vertex inside the trace of `C_g` used by the restricted graph is not in the outer graph of a
later cycle (`ringInner_not_outer`). -/
theorem enc_not_outer {r : Fin s} (hr : su.gR < r) {v : ℕ}
    (hv : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts) :
    v ∉ (T.ringOuter hR arcChoice hN r).verts :=
  (TracedMap.ringInner_not_outer T hR su.hCyl arcChoice hN hr).1 v
    (letterRc_inner_verts su.ext.rc hv)

/-- An edge of a cell of the rectangle is pushed from inside `C_g`. -/
theorem rectCell_edge_in {c : Cell} (hc : c ∈ liftRectCells su.ext.rc su.prep.rect) {e : ℕ}
    (he : e ∈ c.edges) : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨-, ⟨i, hi, rfl⟩, -⟩ :=
    (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.2.2.1 c hc _ he
  exact (su.ext.rc.emb.he_img _).mpr ⟨i, (su.ext.st.hE_sub (su.prep.rect.hE_sub_st hi)).1, rfl⟩

/-! ## The level cycles and the later cycles -/

theorem D_not_outer (i : Fin (3 * n + 3)) (r : Fin s) (h : su.gR.1 + 1 + i.1 < r.1) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) : v ∉ (T.ringOuter hR arcChoice hN r).verts :=
  letterEnc_D_not_outer su.hCyl arcChoice hN r (su.cyc.hD_out i r h) hv

theorem D_edge_inner (i : Fin (3 * n + 3)) (r : Fin s) (h : su.gR.1 + 1 + i.1 < r.1) {e : ℕ}
    (he : e ∈ (su.cyc.D i).edges) : e ∈ (T.ringInner hR arcChoice hN r).edges :=
  letterEnc_D_edge_inner su.hCyl arcChoice hN r (su.cyc.hD_cyc i) (su.cyc.hD_out i r h) he

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The labels of the skeleton -/

/-- The corners and the nodes of the opening are inside `C_g`: the corners and the gaps are on
`Ω_g` (`corner_Ω`, `Ωc_eq`), and the sides `L` and `R` are pushed from inside `C_g`
(`side_in`). -/
theorem open_in (j : Fin 4) {u : ℕ} (hu : u = ch.labels.a j ∨ u ∈ ch.labels.inI j) :
    u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  rcases hu with rfl | hu
  · exact letterRc_Ω_inner su.ext.rc (ch.corner_Ω j).1
  · fin_cases j <;> simp only [labels, letterFin4, List.mem_reverse] at hu
    · exact letterRc_Ω_inner su.ext.rc (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hu]))
    · exact (su.side_in (Or.inr hu)).inner
    · exact letterRc_Ω_inner su.ext.rc (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hu]))
    · exact (su.side_in (Or.inl hu)).inner

theorem quad_in_or_out (i : Fin 4) {u : ℕ} (hu : u ∈ ch.labels.quad i) :
    u ∈ ch.labels.inO i ∨ u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
  letterEnc_quad_in_or_out su.ext.rc ch.labels (fun j _ hu => ch.open_in j hu)
    ch.corner_Ω (fun j _ h => ch.inR_Ω j h) i hu

/-- A node of the cut of piece `i` outside a later cycle is a node of the outer edge of the
piece, since the other labels of the quadrilateral are inside `C_g` (`quad_in_or_out`). -/
theorem ν_out (i : Fin 4) {ν : List ℕ} (hν : ∀ u ∈ ν, u ∈ ch.labels.quad i) {r : Fin s}
    (hr : su.gR < r) :
    ∀ u ∈ ν, u ∈ (T.ringOuter hR arcChoice hN r).verts → u ∈ ch.labels.inO i := fun u hu hO =>
  (ch.quad_in_or_out i (hν u hu)).resolve_right fun hI => su.enc_not_outer hr hI hO

/-- The labels of the opening face are corners and nodes of the opening. -/
theorem fo_mem : ∀ u ∈ [ch.labels.a 0] ++ ch.labels.inI 0 ++ [ch.labels.a 1] ++
    ch.labels.inI 1 ++ [ch.labels.a 2] ++ ch.labels.inI 2 ++ [ch.labels.a 3] ++ ch.labels.inI 3,
    ∃ j, u = ch.labels.a j ∨ u ∈ ch.labels.inI j := by
  intro u hu
  simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h
  exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
    ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩]

namespace PieceRing

variable {ch} (X : ch.PieceRing)

set_option maxHeartbeats 1000000 in
/-- **The opening side of a trace is inside a later cycle.** Let `Γ` be a cycle of the child sphere
whose flags have both ends labeled on a list `Dl` of vertices, and which separates the opening
from the outside. Let `C_r` be a cycle after `C_g` whose outer graph misses `Dl`. Then the labels
on the opening side of `Γ`, and the vertices and edges of the cells whose face `faceA` is on that
side, are in the inner graph of `C_r`.

We use `enc_of_src`. The labels of the opening are inside `C_g` (`open_in`), and so is all of the
rectangle (`MR_in`, `rectCell_in`, `rectCell_edge_in`). In the annulus, take the list `Γ'` of
`letterAnn_ring` for `C_r`. A kept flag whose lift is on the opening side is off the side of the
outer face of `Γ'` (`off_side`): the outer face is not kept (`far_W1`, `far_W2`), and a node of
the cut outside `C_r` is on the outer edge of its piece (`ν_out`). Off that side, the labels and
the cells are inside `C_r` (`letterAnn_ring`). -/
theorem enc_level {Γ : List (Fin X.toChordRing.toRing.fin.A.F)} {Dl : List ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ Dl, X.toChordRing.toRing.fin.A.lab c = some v) ∧
      ∃ v ∈ Dl, X.toChordRing.toRing.fin.A.lab (X.toChordRing.toRing.fin.A.t0 c) = some v)
    (hsep : ¬ X.toChordRing.toRing.fin.A.SameFaceSide Γ X.toChordRing.toRing.fo
      X.toChordRing.toRing.ft)
    (r : Fin s) (hr : su.gR < r) (hDO : ∀ v ∈ Dl, v ∉ (T.ringOuter hR arcChoice hN r).verts) :
    (∀ z, X.toChordRing.toRing.fin.A.SameFaceSide Γ z X.toChordRing.toRing.fo →
      ∀ v, X.toChordRing.toRing.fin.A.lab z = some v →
        v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
    ∀ t : Fin X.toChordRing.cells.length,
      X.toChordRing.toRing.fin.A.SameFaceSide Γ (X.toChordRing.cellRefs t).faceA
        X.toChordRing.toRing.fo →
      (∀ v ∈ X.toChordRing.cells[t].verts, v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
      ∀ e ∈ X.toChordRing.cells[t].edges, e ∈ (T.ringInner hR arcChoice hN r).edges := by
  obtain ⟨Γ', hO, hI, hC⟩ := letterAnn_ring su.ext.rc su.ext.hrings su.hmsA_sides r hr
  have hν0 := ch.ν_out 0 (fun u hu => ch.mem_quad0.mpr hu) hr
  have hν2 := ch.ν_out 2 (fun u hu => ch.mem_quad2.mpr hu) hr
  refine X.toChordRing.enc_of_src hsep X.hfs0 (fun u hu => ?_) (fun i w hw hz v hv => ?_)
    (fun i τ hK hz => ?_)
  · obtain ⟨j, hj⟩ := ch.fo_mem u hu
    exact su.enc_inner hr.le (ch.open_in j hj)
  · fin_cases i
    · exact hI w (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 0 hO hDO hν0 (CrossInput.far_W1 su ch) hw hz) v hv
    · exact su.enc_inner hr.le (su.MR_in ⟨w, hv⟩).1.inner
    · exact hI w (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 2 hO hDO hν2 (CrossInput.far_W2 su ch) hw hz) v hv
    · exact su.enc_inner hr.le (su.MR_in ⟨w, hv⟩).1.inner
  · fin_cases i
    · exact hC τ (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 0 hO hDO hν0 (CrossInput.far_W1 su ch) hK.1 hz)
    · have hc : (liftRectCells su.ext.rc su.prep.rect)[τ.1] ∈
          liftRectCells su.ext.rc su.prep.rect := List.getElem_mem _
      exact ⟨fun v hv => su.enc_inner hr.le (su.rectCell_in hc hv).1.inner,
        fun e he => su.enc_inner_edge hr.le (su.rectCell_edge_in hc he)⟩
    · exact hC τ (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 2 hO hDO hν2 (CrossInput.far_W2 su ch) hK.1 hz)
    · have hc : (liftRectCells su.ext.rc su.prep.rect)[τ.1] ∈
          liftRectCells su.ext.rc su.prep.rect := List.getElem_mem _
      exact ⟨fun v hv => su.enc_inner hr.le (su.rectCell_in hc hv).1.inner,
        fun e he => su.enc_inner_edge hr.le (su.rectCell_edge_in hc he)⟩

theorem enc_ring (sph : BandSphere S.graph n) (hM : sph.M = X.toChordRing.toRing.fin.A)
    (hfo : HEq sph.fOpen X.toChordRing.toRing.fo) (hft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hcells : sph.cells = X.toChordRing.cells) (hrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (i : Fin (3 * n + 2)) (r : Fin s) (hr : su.gR.1 + 1 + i.1 < r.1) :
    (∀ v ∈ sph.insideV i, v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
    ∀ e ∈ sph.insideE i, e ∈ (T.ringInner hR arcChoice hN r).edges :=
  letterEnc_ring_of_level su.hCyl arcChoice hN sph hM hfo hft hcells hrefs i hr
    (hD i ▸ su.cyc.hD_cyc ⟨i.1, by wr_omega⟩) (hD i ▸ su.cyc.hD_out ⟨i.1, by wr_omega⟩ r hr)
    (fun hΓ hsep hgr hDO => X.enc_level hΓ hsep r hgr hDO)

theorem enc_sites (sph : BandSphere S.graph n) (hM : sph.M = X.toChordRing.toRing.fin.A)
    (hfo : HEq sph.fOpen X.toChordRing.toRing.fo) (hft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hcells : sph.cells = X.toChordRing.cells) (hrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) :
    ∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n) :=
  letterEnc_sites_of_ring su.hCyl arcChoice hn hN hc_room sph fun r hr =>
    (X.enc_ring sph hM hfo hft hcells hrefs hD (BandSphere.top n) r hr).1

end PieceRing

end Chords

end LetterCrossSetup


/-- **The middle paths miss the top closed inside of a crosscap** (Lemma 10.7). This is the third
part of `LetterCrossEncloseStatement`, split off since its proof is a long walk in the sources. The
data are as in `LetterCrossEncloseStatement`. We also assume that the society vertices miss the top
closed inside, which `PieceRing.enc_sites` proves, so that a proof may use the input of the host
(`letterCrossInput`).

Sketch of a proof. The paths `3n + 5, …, 4n + 3` lie strictly between the paths `a* = 3n + 4` and
`b* = 5n - 5` of the chords, and miss the chords. In the annulus, the prefix of each radial path up
to `Ω_g` starts at a society vertex, in the outer face, so it is on the far side of `W1` and `W2`
(as in the proof of `CrossInput.far_W1`, with `sameFaceSide_of_path_miss_cycle`). In the rectangle,
the middle of the path runs between the boundaries strictly between the ends of `S1` and `S2`, on
the far side of both. So no kept flag has its label on such a path, and no kept cell meets it. The
path `a*` itself is on the chords `S1`, `W2`, `W1` from the boundaries to the level `3n + 2`, and
beyond that on the far side. A node of a chord labels a flag of the outside face, and it is off the
top cycle (`hfull_miss`). Its flags are on one side of the top trace, the side of the outside. The
top cycle misses all these paths (`hfull_miss`). -/
def LetterCrossRailStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path) (radG1 : Fin g1 → Path)
    (radG2 : Fin g2 → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n),
    sph.M = X.toChordRing.toRing.fin.A →
    HEq sph.fOpen X.toChordRing.toRing.fo →
    HEq sph.fOut X.toChordRing.toRing.ft →
    sph.cells = X.toChordRing.cells →
    HEq sph.refs X.toChordRing.cellRefs →
    (∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) →
    sph.ports = su.openPorts →
    (∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n)) →
    ∀ t : Fin n, ∀ v ∈ (P_paths (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts,
      v ∉ sph.insideV (BandSphere.top n)

/-- **The closed insides of the traces of a crosscap** (`LetterCrossEncloseStatement`, Lemma 10.7),
from the part on the middle paths (`LetterCrossRailStatement`). The first part is
`PieceRing.enc_ring` with the cycle `C (g + i + 2)`, and the second is `PieceRing.enc_sites`. -/
theorem letterCrossEnclose_of_rail (hrail : LetterCrossRailStatement) :
    LetterCrossEncloseStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g1 g2 P_paths radX₀ radY₀ radG1 radG2 su
    ch X sph hM hfo hft hcells hrefs hD hports
  have hsites := X.enc_sites sph hM hfo hft hcells hrefs hD
  refine ⟨fun i hi => X.enc_ring sph hM hfo hft hcells hrefs hD i _ ?_, hsites,
    hrail T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 su ch X sph hM hfo hft
      hcells hrefs hD hports hsites⟩
  simp only [LetterCrossSetup.gR]
  wr_omega

end

end MinorDecomp
