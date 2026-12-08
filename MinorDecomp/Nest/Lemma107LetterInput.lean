module

public import MinorDecomp.Nest.Lemma107LetterSphere
public import MinorDecomp.Nest.Lemma107LetterHost
import MinorDecomp.Wram.FastArithHook

/-!
# The input of the host of a crosscap band, as a statement

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) returns the
ordinary part of the surface of a crosscap band, and lists the outstanding graph: what is left of
`G - Z` outside the band, with contact only at the opening nodes.

For a crosscap the band is made of two sources: the refined annulus outside `C_g` and the refined
rectangle inside it. We take as outstanding vertices (`Vout`) the vertices of `G - Z` in neither
source, together with the opening nodes. The outstanding edges (`Eout`) are the edges between
outstanding vertices that lie in no cell of a source.

The host statement `LetterCrossHostStatement` takes its data as a `LetterCrossHostInput`. Here we
state that the restricted graph gives this input (`LetterCrossInputStatement`), so that its proof
can be given apart from the rest of `BandSphereData`.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path} {radG1 : Fin g1 → Path}
  {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-- A vertex of the refined annulus: a node of its map, or a vertex of one of its cells. -/
def InA (v : ℕ) : Prop :=
  su.msA.M'.toNodeMap.IsNode v ∨ ∃ c ∈ su.ext.rc.outerCells, v ∈ c.verts

/-- A vertex of the refined rectangle: a node of its map, or a vertex of one of its cells. -/
def InR (v : ℕ) : Prop :=
  su.msR.M'.toNodeMap.IsNode v ∨ ∃ c ∈ liftRectCells su.ext.rc su.prep.rect, v ∈ c.verts

/-- **The outstanding vertices**: the vertices of `G - Z` in neither source,
and the opening nodes. -/
def Vout : Set ℕ :=
  {v | v < S.graph.n ∧ v ∉ su.Zs ∧ ((¬ su.InA v ∧ ¬ su.InR v) ∨ v ∈ su.openPorts)}

/-- **The outstanding edges**: the edges between outstanding vertices that lie
in no cell of a source. -/
def Eout : Set ℕ :=
  {e | ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ su.Vout ∧
    (S.graph.edge ⟨e, h⟩).2 ∈ su.Vout ∧ (∀ c ∈ su.ext.rc.outerCells, e ∉ c.edges) ∧
    ∀ c ∈ liftRectCells su.ext.rc su.prep.rect, e ∉ c.edges}

end LetterCrossSetup

/-- **The input of the host of a crosscap** (Lemma 10.7).
Take the restriction `su` of a crosscap band, its chords `ch`, the cycle `X` of its four pieces, and
a traced sphere `sph` on the child sphere of `X`, tied to it as in `LetterCrossSphereStatement`,
whose top closed inside misses the society vertices. Then:

* the data `LetterCrossHostInput` of the host hold, for the deletions `Zs` and the outstanding
  graph `Vout`, `Eout`;
* the outstanding graph lies in the inner graph of the cycle `C (g + 2)`, where `g = c + L + 1`;
* the middle paths `3n + 4, …, 4n + 3` miss the outstanding vertices.

Sketch of a proof.

1. *The sources.* `Ma` is the refined annulus `su.msA` with the cells `su.ext.rc.outerCells`, its
   hole `fa` turned by the shift, and its outer face around the society vertices. `Mr` is the
   refined rectangle `su.msR` with the lifted cells and its cap `fr`. The cell conditions come from
   `letterAnnulus_cells` and `letterRect_cells`, and the faces from `hole_labs` and `cap_labs`. The
   corners and boundaries are those of `su.prep.rect`, pushed by `su.ext.rc.emb.vEmb`, and the gaps
   are `su.prep.inG1` and `su.prep.inG2` (`su.prep.hrot`).
2. *Shared vertices.* A vertex of both sources is inside the closed inner graph and the outer
   graph of `C_g`, so it is on `Ω_g` (`inOut`). On `Ω_g` the rectangle has only its boundaries.
3. *The chords and the cycle* are those of `ch` and `X.toChordRing`. The chords run on cells by
   `letterAnnulus_chord_off` and `letterRect_chord_off`, their ends and order come from
   `ends_order`, and the outer face is on the far side of `W1` and `W2`, since the society vertices
   are off the cuts and the arcs run along the hole.
4. *The outside face* reads the labels `b` and `inO` of the cycle (`hfs1`, `ft_faceLabs`), which are
   the stretches of `letterCrossFt`. These are nodes of level `3n + 2` or boundary nodes beyond the
   paths of `D_{3n+2}`, so they miss the top cycle.
5. *The graph.* The sources miss `Z`, since `Z` is strictly inside `C_g` and off the rectangle.
   Every vertex of `G - Z` outside `Vout` is in a source by the definition of `Vout`. An edge of
   `G - Z` at a vertex of a source that is not an opening node lies in a cell of that source: an
   edge at a vertex strictly outside `C_g` lies in an outer cell, and an edge at a boundary node or
   a vertex of the rectangle lies in a cell of the rectangle, since the sides `L` and `R` bound the
   rectangle. This gives `cover_E`. The society vertices are on the outer face of the annulus, off
   `Ω_g`.
6. *Enclosure.* An outstanding vertex is in no source, or an opening node, so it is in the closed
   inner graph of `C_g`. The inner graphs of the cycles grow outwards.
7. *The middle paths* are outside `C_g` or in the rectangle (`hmid_verts_or`), so they are in a
   source. They miss the corners and sides, which are on other paths, and the gaps, since they
   meet `Ω_g` only on the boundaries (`hbx_Ω_inX`, `hby_Ω_inY`). -/
def LetterCrossInputStatement : Prop :=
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
    Nonempty (LetterCrossHostInput S su.Zs su.Vout su.Eout sph) ∧
    ((∀ v ∈ su.Vout, v ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ su.Eout, e ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).edges) ∧
    ∀ t : Fin n, ∀ v ∈ (P_paths (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts, v ∉ su.Vout

end

end MinorDecomp
