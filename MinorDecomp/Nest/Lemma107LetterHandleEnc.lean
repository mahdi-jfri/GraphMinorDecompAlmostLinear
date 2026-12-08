module

public import MinorDecomp.Nest.Lemma107LetterCrossEnc
public import MinorDecomp.Nest.Lemma107LetterHandleSphere
public import MinorDecomp.Nest.Lemma107LetterHandleSides
public import MinorDecomp.Nest.Lemma107LetterHandleCells
public import MinorDecomp.Nest.LetterHandleInputSrc
import MinorDecomp.Wram.FastArithHook

/-!
# The closed insides of a handle band lie inside the cycles

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026) asks that the closed inside of level `i`
lies in the inner graph of the cycle `C (g + i + 2)`, for `i < 3n`, and that the society vertices
miss the top closed inside. Here we prove both for a handle, as `Nest/Lemma107LetterCrossEnc.lean`
does for a crosscap.

The child sphere of a handle is pasted from the four pieces `W1`, `W4`, `W3`, `W2` of the refined
annulus outside `C_g` and the four pieces of the two refined rectangles inside `C_g`. The labels
of the opening and all of the rectangles are inside `C_g`. In the annulus, a kept flag whose lift
is on the opening side of a trace is off the side of the outer face of the list `Γ'` of
`letterAnn_ring` (`LetterChordRing.off_side`), so it is inside the later cycle.

The third part of `LetterHandleEncloseStatement`, that the middle paths miss the top closed
inside, is split off as `LetterHandleRailStatement` (`letterHandleEnclose_of_rail`), as for a
crosscap.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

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

/-- An edge of a cell of the rectangle of `φ` is pushed from inside `C_g`. -/
theorem rectCell_edge_in {φ : Fin 2} {c : Cell}
    (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ)) {e : ℕ} (he : e ∈ c.edges) :
    e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨-, ⟨i, hi, rfl⟩, -⟩ :=
    (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.2.2.2.1 c hc _ he
  exact (su.ext.rc.emb.he_img _).mpr
    ⟨i, ((su.ext.st φ).hE_sub ((su.prep.rect φ).hE_sub_st hi)).1, rfl⟩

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
`Ω_g` (`corner_Ω`, `Ωc_eq`), and the sides `L` and `R` of the rectangles are pushed from inside
`C_g` (`side_inR`). -/
theorem open_in (j : Fin 8) {u : ℕ} (hu : u = ch.labels.a j ∨ u ∈ ch.labels.inI j) :
    u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  rcases hu with rfl | hu
  · exact letterRc_Ω_inner su.ext.rc (ch.corner_Ω j).1
  · fin_cases j <;> simp only [labels, letterFin8, List.mem_reverse] at hu <;> first
      | exact (su.side_inR (Or.inr hu)).isIn.inner
      | exact (su.side_inR (Or.inl hu)).isIn.inner
      | exact letterRc_Ω_inner su.ext.rc (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hu]))

theorem quad_in_or_out (i : Fin 8) {u : ℕ} (hu : u ∈ ch.labels.quad i) :
    u ∈ ch.labels.inO i ∨ u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
  letterEnc_quad_in_or_out su.ext.rc ch.labels (fun j _ hu => ch.open_in j hu)
    ch.corner_Ω (fun j _ h => ch.inR_Ω j h) i hu

/-- A node of the cut of piece `i` outside a later cycle is a node of the outer edge of the
piece, since the other labels of the quadrilateral are inside `C_g` (`quad_in_or_out`). -/
theorem ν_out (i : Fin 8) {ν : List ℕ} (hν : ∀ u ∈ ν, u ∈ ch.labels.quad i) {r : Fin s}
    (hr : su.gR < r) :
    ∀ u ∈ ν, u ∈ (T.ringOuter hR arcChoice hN r).verts → u ∈ ch.labels.inO i := fun u hu hO =>
  (ch.quad_in_or_out i (hν u hu)).resolve_right fun hI => su.enc_not_outer hr hI hO

/-- The labels of the opening face are corners and nodes of the opening. -/
theorem fo_mem : ∀ u ∈ [ch.labels.a 0] ++ ch.labels.inI 0 ++ [ch.labels.a 1] ++
    ch.labels.inI 1 ++ [ch.labels.a 2] ++ ch.labels.inI 2 ++ [ch.labels.a 3] ++
    ch.labels.inI 3 ++ [ch.labels.a 4] ++ ch.labels.inI 4 ++ [ch.labels.a 5] ++
    ch.labels.inI 5 ++ [ch.labels.a 6] ++ ch.labels.inI 6 ++ [ch.labels.a 7] ++
    ch.labels.inI 7, ∃ j, u = ch.labels.a j ∨ u ∈ ch.labels.inI j := by
  intro u hu
  simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
    ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩, ⟨5, Or.inl h⟩,
    ⟨5, Or.inr h⟩, ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩, ⟨7, Or.inr h⟩]

namespace PieceRing

variable {ch} (X : ch.PieceRing)

set_option maxHeartbeats 2000000 in
/-- **The opening side of a trace is inside a later cycle.** Let `Γ` be a cycle of the child sphere
whose flags have both ends labeled on a list `Dl` of vertices, and which separates the opening
from the outside. Let `C_r` be a cycle after `C_g` whose outer graph misses `Dl`. Then the labels
on the opening side of `Γ`, and the vertices and edges of the cells whose face `faceA` is on that
side, are in the inner graph of `C_r`.

We use `enc_of_src`. The labels of the opening are inside `C_g` (`open_in`), and so are the two
rectangles (`MR_in`, `rectCell_in`, `rectCell_edge_in`). In the annulus, take the list `Γ'` of
`letterAnn_ring` for `C_r`. A kept flag whose lift is on the opening side is off the side of the
outer face of `Γ'` (`off_side`): the outer face is not kept (`far_W1` … `far_W4`), and a node of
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
  have hν4 := ch.ν_out 4 (fun u hu => ch.mem_quad4.mpr hu) hr
  have hν6 := ch.ν_out 6 (fun u hu => ch.mem_quad6.mpr hu) hr
  have hrect : ∀ φ (τ : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length),
      (∀ v ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[τ].verts,
        v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
      ∀ e ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[τ].edges,
        e ∈ (T.ringInner hR arcChoice hN r).edges := fun φ τ =>
    ⟨fun v hv => su.enc_inner hr.le (su.rectCell_in (List.getElem_mem τ.2) hv).1.isIn.inner,
      fun e he => su.enc_inner_edge hr.le (su.rectCell_edge_in (List.getElem_mem τ.2) he)⟩
  refine X.toChordRing.enc_of_src hsep X.hfs0 (fun u hu => ?_) (fun i w hw hz v hv => ?_)
    (fun i τ hK hz => ?_)
  · obtain ⟨j, hj⟩ := ch.fo_mem u hu
    exact su.enc_inner hr.le (ch.open_in j hj)
  · fin_cases i
    · exact hI w (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 0 hO hDO hν0 (HandleInput.far_W1 su ch) hw hz) v hv
    · exact su.enc_inner hr.le (su.MR_in ⟨w, hv⟩).1.isIn.inner
    · exact hI w (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 2 hO hDO hν2 (HandleInput.far_W4 su ch) hw hz) v hv
    · exact su.enc_inner hr.le (su.MR_in ⟨w, hv⟩).1.isIn.inner
    · exact hI w (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 4 hO hDO hν4 (HandleInput.far_W3 su ch) hw hz) v hv
    · exact su.enc_inner hr.le (su.MR_in ⟨w, hv⟩).1.isIn.inner
    · exact hI w (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 6 hO hDO hν6 (HandleInput.far_W2 su ch) hw hz) v hv
    · exact su.enc_inner hr.le (su.MR_in ⟨w, hv⟩).1.isIn.inner
  · fin_cases i
    · exact hC τ (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 0 hO hDO hν0 (HandleInput.far_W1 su ch) hK.1 hz)
    · exact hrect 1 τ
    · exact hC τ (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 2 hO hDO hν2 (HandleInput.far_W4 su ch) hK.1 hz)
    · exact hrect 0 τ
    · exact hC τ (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 4 hO hDO hν4 (HandleInput.far_W3 su ch) hK.1 hz)
    · exact hrect 1 τ
    · exact hC τ (X.toChordRing.off_side ch.labels ch.labels_nodup (fun i => X.hquad i) X.hfs0
        ch.fo_mem (D := {v | v ∈ Dl}) hΓ hsep 6 hO hDO hν6 (HandleInput.far_W2 su ch) hK.1 hz)
    · exact hrect 0 τ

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

end LetterHandleSetup

/-- **The middle paths miss the top closed inside of a handle** (Lemma 10.7). This is the third part
of `LetterHandleEncloseStatement`, split off as for a crosscap (`LetterCrossRailStatement`). The
data are as in `LetterHandleEncloseStatement`. We also assume that the society vertices miss the top
closed inside, which `PieceRing.enc_sites` proves, so that a proof may use the input of the host
(`letterHandleInput`).

Sketch of a proof. In each family, the paths `3n + 5, …, 4n + 3` lie strictly between the paths
`a* = 3n + 4` and `b* = 5n - 5` of the chords, and miss the chords. In the annulus, the prefix of
each radial path up to `Ω_g` starts at a society vertex, in the outer face, so it is on the far side
of the four annulus chords (as in the proof of `HandleInput.far_W1`). In a rectangle, the middle of
the path runs between the boundaries strictly between the ends of the two chords of the rectangle,
on the far side of both. So no kept flag has its label on such a path, and no kept cell meets it.
The path `a*` itself is on the chords from the boundaries to the level `3n + 2`, and beyond that on
the far side. A node of a chord labels a flag of the outside face, and it is off the top cycle
(`hfull_miss`), so its flags are on the side of the outside of the top trace. The top cycle misses
all these paths (`hfull_miss`). -/
def LetterHandleRailStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin g → Path)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n),
    sph.M = X.toChordRing.toRing.fin.A →
    HEq sph.fOpen X.toChordRing.toRing.fo →
    HEq sph.fOut X.toChordRing.toRing.ft →
    sph.cells = X.toChordRing.cells →
    HEq sph.refs X.toChordRing.cellRefs →
    (∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) →
    sph.ports = su.openPorts →
    (∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n)) →
    ∀ (φ : Fin 2) (t : Fin n), ∀ v ∈ (P_paths φ (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts,
      v ∉ sph.insideV (BandSphere.top n)

/-- **The closed insides of the traces of a handle** (`LetterHandleEncloseStatement`, Lemma 10.7),
from the part on the middle paths (`LetterHandleRailStatement`). The first part is
`PieceRing.enc_ring` with the cycle `C (g + i + 2)`, and the second is `PieceRing.enc_sites`. -/
theorem letterHandleEnclose_of_rail (hrail : LetterHandleRailStatement) :
    LetterHandleEncloseStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG su ch X sph
    hM hfo hft hcells hrefs hD hports
  have hsites := X.enc_sites sph hM hfo hft hcells hrefs hD
  refine ⟨fun i hi => X.enc_ring sph hM hfo hft hcells hrefs hD i _ ?_, hsites,
    hrail T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG su ch X sph hM hfo hft
      hcells hrefs hD hports hsites⟩
  simp only [LetterHandleSetup.gR]
  wr_omega

end

end MinorDecomp
