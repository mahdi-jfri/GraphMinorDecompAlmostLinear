module

public import MinorDecomp.Nest.Lemma107BandLink
import MinorDecomp.Wram.FastArithHook

/-!
# The last step of Lemma 10.7

From a `BandSphereData` we get the band picture (`toPicture`) and, for every assignment at a level
`m` with `m + q = 3n`, the children (`bandChildren`). The children are read from
the drawing: `childrenOf` builds them from any filled host and any child of each
sphere. The parts are proved in the other `Lemma107Band*` files:

* the rendition `B` with one vortex cell per opening: `holesFill`;
* the child cylinder of each opening: `childOf`, with its cycles `child_rings` and the enclosure
  of its last cycle `child_enclose`;
* the child radial paths and where they end: `childRay_isRays`, `childRay_embed`, `rayEnd_spec`;
* the extensions by the legs: `ext_paths`, `ext_sub` and `ext_disj`.

So Lemma 10.7 for a kind of band follows once each input has a `BandSphereData`
(`lemma107Kind_of_data`).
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

/-- The host filled at an assignment at level `m`: a rendition `B` of `S - Z - Z₂` whose vortex
cell of opening `o` holds `holeV`/`holeE` (`HostFillOut`). -/
abbrev HostFill (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings)) :=
  HostFillOut S.graph {v | v < S.graph.n ∧ v ∉ d.Z ∪ Z₂}
    {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ d.Z ∪ Z₂ ∧
      (S.graph.edge ⟨j, h⟩).2 ∉ d.Z ∪ Z₂}
    S.sites d.host d.hole (d.holeV m Z₂ side) (d.holeE m Z₂ side)

/-- A terminal of a filled vortex cell is a node of the top trace of its sphere. -/
theorem fill_port_top {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    (out : d.HostFill m Z₂ side) (o : Fin κ.openings) :
    ∀ v ∈ out.B.cells[out.holes o].ports, v ∈ (d.sph o).topList := by
  intro v hv
  rw [out.hole_ports o, d.hole_ports o] at hv
  split_ifs at hv
  · exact List.mem_reverse.mp hv
  · exact hv

/-- **The children of an assignment, read from the drawing**: for an
assignment at a level `m` with `m + q = 3n`, any filled host `out` (the vortex cells of the host
filled with what the assignment gives each opening) and any child `ch o` of each sphere (the
sphere cut at the trace of level `m`, with the center given by the assignment) give the
`BandChildren` of the band picture of `d`. The child radial paths are the segments of the gap radial
paths from `join` to `rayEnd`, pulled back to the children. -/
@[expose] noncomputable def childrenOf (hCyl : R.IsCylindrical) {hs : 0 < s}
    (hP : T.IsRays hR arcChoice hN hs P) (hgap : ∀ o, StrictMono (gap o)) {m q : ℕ}
    (hmq : m + q = 3 * n) (hq : 0 < q) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    (hA : d.IsAssign m Z₂ side) (out : d.HostFill m Z₂ side)
    (ch : (o : Fin κ.openings) → d.ChildOf hmq Z₂ side o) :
    BandChildren (d.toPicture hP) m q hmq hq Z₂ side where
  B := out.B
  holes := out.holes
  B_rend := out.rend
  B_euler := out.euler.trans d.host_euler
  B_orient := out.orient.trans d.host_orient
  holes_inj := out.holes_inj
  holes_disj := out.holes_disj
  ordinary := out.ordinary
  hole_verts := out.hole_verts
  hole_edges := out.hole_edges
  hole_ports := fun o v hv => (d.sph o).mem_D_of_mem_topList (d.fill_port_top out o v hv)
  S' := fun o => (ch o).S_c
  emb := fun o => (ch o).emb.recast
    (fun v => (d.childOf_verts hmq hA (ch o) v).trans (out.hole_verts o v).symm)
    (fun e => (d.childOf_edges hmq hA (ch o) e).trans (out.hole_edges o e).symm)
    (by rw [out.hole_ports o, d.hole_ports o, (ch o).hΩ_eq])
  R' := fun o => (ch o).R_c
  T' := fun o => (ch o).T_c
  hR' := fun o => (ch o).hR_c
  arcChoice' := fun o => (ch o).arcChoice_c
  C' := fun o => (ch o).C_c
  hN' := fun o => (ch o).hN_c
  P' := fun o => d.childRay (hP := hP) (hmq := hmq) (ch o)
  child_valid := fun o =>
    ⟨(ch o).hS_c, (ch o).hCyl_c, d.childRay_isRays hP hmq hA hgap hq (ch o)⟩
  rings := fun o k => d.child_rings hmq hA (ch o) k
  rayEnd := fun o k => d.rayEnd hP (by wr_omega) o k
  rayEnd_spec := fun o k => ⟨d.join_lt_rayEnd hP (by wr_omega) o k, d.rayEnd_spec hP (by wr_omega) o k⟩
  rays := fun o k => d.childRay_embed hP hmq hA (ch o) k
  inner_enclose := fun o => d.child_enclose hmq hA hq (ch o)
  extend_paths := fun pairs' F hF => d.ext_paths hP hmq hA hCyl hgap hq ch pairs' F hF
  extend_sub := fun o H Sel hH hs => d.ext_sub hP hmq hA hCyl hq (ch o) H Sel hH hs
  extend_disjoint := fun o₁ o₂ H₁ H₂ Sel₁ Sel₂ h₁ h₂ hs₁ hs₂ hd =>
    d.ext_disj hP hmq hA hgap hq ch o₁ o₂ H₁ H₂ Sel₁ Sel₂ h₁ h₂ hs₁ hs₂ hd

/-- **The children of an assignment**: every assignment of the band picture of
`d` at a level `m` with `m + q = 3n` has its `BandChildren`, from the filled host (`holesFill`)
and the child of each sphere (`childOf`). -/
theorem bandChildren (hCyl : R.IsCylindrical) {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    (hgap : ∀ o, StrictMono (gap o)) (m q : ℕ) (hmq : m + q = 3 * n) (hq : 0 < q)
    (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings))
    (hA' : (d.toPicture hP).IsAssignment m Z₂ side) :
    Nonempty (BandChildren (d.toPicture hP) m q hmq hq Z₂ side) := by
  have hA : d.IsAssign m Z₂ side := (d.isAssignment_iff hP m Z₂ side).mp hA'
  obtain ⟨out⟩ := d.holesFill (by wr_omega) hA
  exact ⟨d.childrenOf hCyl hP hgap hmq hq hA out fun o => (d.childOf hmq hA o).some⟩

include d in
/-- **The last step of Lemma 10.7**: a `BandSphereData` gives the band picture
and the children of every assignment, as `Lemma107KindStatement` asks. -/
theorem picture_children (hCyl : R.IsCylindrical) {hs : 0 < s}
    (hP : T.IsRays hR arcChoice hN hs P) (hgap : ∀ o, StrictMono (gap o)) :
    ∃ pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap,
      ∀ (m q : ℕ) (hmq : m + q = 3 * n) (hq : 0 < q) (Z₂ : Finset ℕ)
        (side : ℕ → Option (Fin κ.openings)),
        pic.IsAssignment m Z₂ side → Nonempty (BandChildren pic m q hmq hq Z₂ side) :=
  ⟨d.toPicture hP, d.bandChildren hCyl hP hgap⟩

end BandSphereData

/-- **The input of the last step of Lemma 10.7 for bands of kind `κ`**: every input of
`Lemma107KindStatement D κ`, with every binder in the same order, has a `BandSphereData`. -/
def Lemma107KindData (D : ℕ → ℕ) (κ : BandKind) : Prop :=
  ∀ {p n : ℕ}, 5 ≤ p → 10 ≤ n →
  ∀ {S : Society}, S.IsValid → ¬ (completeGraph p).HasMinor S.graph →
  ∀ {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S), R.IsCylindrical →
  ∀ (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path), T.IsRays hR arcChoice hN hs P →
  ∀ (c : Fin s), c.1 + D p * n < s →
  ∀ (r : ℕ), D p * n ≤ r →
  ∀ (blk : Fin (κ.blocks * r) → Fin K), StrictMono blk →
  ∀ (L Gd : List Path) (gpairs : List (ℕ × ℕ)), L.length = (κ.pairs r).length →
    IsRayLinkage S P (bandRayPairs κ r blk ++ gpairs) (L ++ Gd)
      (T.ringOuter hR arcChoice hN c) →
    (κ = .planar ∨ gpairs = []) →
    (∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2) →
  ∀ (nG : Fin κ.openings → ℕ) (gap : (o : Fin κ.openings) → Fin (nG o) → Fin K),
    (∀ o, StrictMono (gap o)) → (∀ o k, κ.InGap r blk o.1 (gap o k).1) →
  Nonempty (BandSphereData D p n T hR arcChoice hN P c.1 κ r blk L Gd gpairs nG gap)

/-- **Lemma 10.7 for one kind from its sphere data**: the last step (`picture_children`) turns
`Lemma107KindData D κ` into `Lemma107KindStatement D κ`. -/
theorem lemma107Kind_of_data {D : ℕ → ℕ} {κ : BandKind} (h : Lemma107KindData D κ) :
    Lemma107KindStatement D κ := by
  intro p n hp hn S hS hK R T hR hC arcChoice s hs C hN K P hP c hc r hr blk hblk L Gd gpairs
    hL hlink hpl hout nG gap hgap hin
  obtain ⟨d⟩ := h hp hn hS hK T hR hC arcChoice hs hN P hP c hc r hr blk hblk L Gd gpairs hL
    hlink hpl hout nG gap hgap hin
  exact d.picture_children hC hP hgap

/-- Lemma 10.7 for one kind, with a computable constant, from its sphere data. -/
def Lemma107KindHyp.ofData {κ : BandKind} (D : ℕ → ℕ) (hD : Computable D)
    (h : Lemma107KindData D κ) : Lemma107KindHyp κ :=
  ⟨D, hD, lemma107Kind_of_data h⟩

end

end MinorDecomp
