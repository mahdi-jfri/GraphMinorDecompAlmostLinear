module

public import MinorDecomp.Nest.Lemma107LetterCrossRing
public import MinorDecomp.Nest.Lemma107BandData
import MinorDecomp.Wram.FastArithHook

/-!
# The traced sphere of a crosscap band, as a statement

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the level
cycles `D_1, …, D_{3n+2}` of a crosscap band in the child sphere: the sphere glued from the four
pieces cut off the refined annulus and the refined rectangle. `BandSphereData` asks for this sphere
as a `BandSphere`, with the traces of the level cycles, their sides, and the facts on the closed
insides.

Here we state it for a crosscap (`LetterCrossSphereStatement`), so that its proof can be given
apart from the rest of `BandSphereData`. The facts on the closed insides of the traces are a
second statement (`LetterCrossEncloseStatement`), since they need only the sides of the traces.
We also name the opening nodes (`openPorts`) and the deletions pushed to `S` (`Zs`).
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

/-- The opening nodes of a crosscap band: around the opening we meet the corner
`xR`, the first gap, the corner `y1`, the side `L`, the corner `x1`, the second gap backwards,
the corner `yR`, and the side `R` backwards. These are the labels of the opening face of the cycle
of pieces. -/
abbrev openPorts : List ℕ :=
  [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++ su.prep.inG2.reverse ++ [su.yR'] ++
    su.Rs.reverse

/-- The deletions of the strip, pushed to `S`. -/
abbrev Zs : Finset ℕ := su.ext.Z_g.image su.ext.rc.emb.vEmb

end LetterCrossSetup

/-- **The traced sphere of a crosscap** (Lemma 10.7). Take the restriction
`su` of a crosscap band, its chords `ch` and the cycle `X` of its four pieces. Then there is a
traced sphere `sph` on the child sphere of `X`: same map, opening face, outside face, cells and
refinements. Its level cycles are those of the restricted graph, and its opening nodes are
`openPorts`. Moreover, the nodes of the top trace on the gap radial paths of the second gap, before
these reach `Ω_g`, come in gap order along the top trace, with no wrap around. This is the order of
the terminals of the vertex cell of the host.

The facts on the closed insides of the traces are a separate statement,
`LetterCrossEncloseStatement`.

Sketch of a proof.

1. *The cells.* The cells of `X` are the cells of the sources kept by the four cuts. Their
   conditions hold by `PieceRing.cell_ord` and the rest of `Nest/Lemma107LetterCrossCells.lean`.
2. *The terminals.* The opening face reads `openPorts` (`hfs0`, `fo_faceLabs`), and these labels are
   distinct (`labels_nodup`). They miss `D 0`: the corners and the gaps are on `Ω_g`, which `D 0`
   meets only at boundary nodes, and the sides `L` and `R` are other paths.
3. *`D_cov`*. Walk along each part of `D_l` (`LetterChord.keptCell_walk`). The
   path middles cross the rectangle, and the parts outside `C_g` run in the annulus. A run of
   edges in one source starts at a boundary node strictly inside the arc of the cut, an inner
   corner. Inside a run each node is off the cut, since the paths of `D_l` lie strictly between the
   paths of the chords. So each cell crossed is kept, and it is a cell of `X`.
4. *The traces.* Trace each `D_l` through the cells of `X` (`traceSimplePath_in_cells`) on
   two halves cut at boundary nodes, and close it up (`letterIsCycle_of_labels`). This gives
   `Γ_cyc`, `Γ_lab`, `Γ_nodes` and `Γ_match`. `Γ_len` holds since `D_l` has at least four nodes, two
   on each boundary.
5. *Sides*. `ring_levels` gives `Γ_sep` and `Γ_nested`: each trace crosses the
   four seams once each, in the order of the pieces, and for `l < l'` the trace of `l'` meets the
   seam on the boundary beyond the nodes of the trace of `l`, since its paths are further out.
6. *The order on the top trace.* Trace `D_{3n+2}` in its own order, from the start of its first
   path middle. The gap radial paths meet it only on its last part `arcW`, and there in gap order
   (`hG2_trim`, `hG2_order`). So their nodes are read last on the top trace, in gap order. -/
def LetterCrossSphereStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path) (radG1 : Fin g1 → Path)
    (radG2 : Fin g2 → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (X : ch.PieceRing),
  ∃ sph : BandSphere S.graph n,
    sph.M = X.toChordRing.toRing.fin.A ∧
    HEq sph.fOpen X.toChordRing.toRing.fo ∧
    HEq sph.fOut X.toChordRing.toRing.ft ∧
    sph.cells = X.toChordRing.cells ∧
    HEq sph.refs X.toChordRing.cellRefs ∧
    (∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) ∧
    sph.ports = su.openPorts ∧
    ∀ w : Fin g2 → ℕ,
      (∀ k, w k ∈ ((radG2 k).subpath 0 (su.cyc.fg2 k)).verts ∧
        w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList

/-- **The closed insides of the traces of a crosscap** (Lemma 10.7). Take the restriction `su` of a
crosscap band, its chords `ch`, the cycle `X` of its four pieces, and a traced sphere `sph` on the
child sphere of `X`, tied to it as in `LetterCrossSphereStatement`. Then:

* *enclose*: for `i < 3n`, the closed inside of level `i` lies in the inner graph of
  the cycle `C (g + i + 2)`, where `g = c + L + 1`;
* the society vertices miss the top closed inside;
* the middle paths `3n + 4, …, 4n + 3` miss the top closed inside.

Only the sides of the traces matter here, and these do not depend on where a trace starts.

Sketch of a proof.

1. *enclose.* A flag on the opening side of `Γ_i` is joined to the opening face without crossing
   `Γ_i`. In the annulus this keeps it inside the cycle `C (g + i + 1)`, which `Γ_i` follows
   between the paths. In the rectangle every vertex is inside `C_g`. The cells read by their face
   `faceA` follow.
2. *The society vertices and the middle paths.* They lie in the annulus away from the hole, or in
   the rectangle strictly between the paths of `D_{3n+2}`, so they are on the side of the outside
   face of the top trace. -/
def LetterCrossEncloseStatement : Prop :=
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
    (∀ (i : Fin (3 * n + 2)), i.1 < 3 * n →
      (∀ v ∈ sph.insideV i, v ∈ (T.ringInner hR arcChoice hN
        ⟨c + Wall.lemma106L p + 1 + i.1 + 2, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ sph.insideE i, e ∈ (T.ringInner hR arcChoice hN
        ⟨c + Wall.lemma106L p + 1 + i.1 + 2, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).edges) ∧
    (∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n)) ∧
    ∀ t : Fin n, ∀ v ∈ (P_paths (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts,
      v ∉ sph.insideV (BandSphere.top n)

end

end MinorDecomp
