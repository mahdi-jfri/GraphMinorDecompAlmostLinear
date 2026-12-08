module

public import MinorDecomp.Nest.Lemma107LetterHandleRing
public import MinorDecomp.Nest.Lemma107BandData
import MinorDecomp.Wram.FastArithHook

/-!
# The traced sphere of a handle band, as a statement

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the level
cycles `D_1, …, D_{3n+2}` of a band in the child sphere: the sphere glued from the pieces cut off
the refined maps. For a handle these are the refined annulus and the two refined rectangles, and
there are eight pieces. `BandSphereData` asks for this sphere as a `BandSphere`, with the traces of
the level cycles, their sides, and the facts on the closed insides.

Here we state it for a handle (`LetterHandleSphereStatement`), as for a crosscap
(`LetterCrossSphereStatement`). The facts on the closed insides of the traces are a second
statement (`LetterHandleEncloseStatement`). We also name the opening nodes (`openPorts`) and the
deletions pushed to `S` (`Zs`).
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

/-- The opening nodes of a handle band: around the opening we meet the corner
`xR` of `A`, the gap `G1`, the corner `x1` of `B`, the left side of `B` backwards, the corner `y1`
of `B`, the gap `G4`, the corner `x1` of `A`, the left side of `A` backwards, the corner `y1` of
`A`, the gap `G3`, the corner `yR` of `B`, the right side of `B` backwards, the corner `xR` of `B`,
the gap `G2`, the corner `yR` of `A`, and the right side of `A` backwards. These are the labels of
the opening face of the cycle of pieces. -/
abbrev openPorts : List ℕ :=
  [su.xR' 0] ++ su.prep.inG1 ++ [su.x1' 1] ++ (su.Ls 1).reverse ++ [su.y1' 1] ++ su.prep.inG4 ++
    [su.x1' 0] ++ (su.Ls 0).reverse ++ [su.y1' 0] ++ su.prep.inG3 ++ [su.yR' 1] ++
    (su.Rs 1).reverse ++ [su.xR' 1] ++ su.prep.inG2 ++ [su.yR' 0] ++ (su.Rs 0).reverse

/-- The deletions of the strips, pushed to `S`. -/
abbrev Zs : Finset ℕ := su.ext.Z_g.image su.ext.rc.emb.vEmb

end LetterHandleSetup

/-- **The traced sphere of a handle** (Lemma 10.7). Take the restriction
`su` of a handle band, its chords `ch` and the cycle `X` of its eight pieces. Then there is a
traced sphere `sph` on the child sphere of `X`: same map, opening face, outside face, cells and
refinements. Its level cycles are those of the restricted graph, and its opening nodes are
`openPorts`. Moreover, the nodes of the top trace on the gap radial paths, before these reach `Ω_g`,
come in gap order along the top trace, with no wrap around.

The facts on the closed insides of the traces are a separate statement,
`LetterHandleEncloseStatement`.

Sketch of a proof. It follows the crosscap (`letterCrossSphere`), with eight pieces.

1. *The cells.* The cells of `X` are the cells of the sources kept by the eight cuts.
2. *The terminals.* The opening face reads `openPorts` (`hfs0`), and these labels are distinct. They
   miss `D 0`: the corners and the gaps are on `Ω_g`, which `D 0` meets only at boundary nodes, and
   the sides of the rectangles are other paths.
3. *`D_cov`*. Walk along each of the eight parts of `D_l`. The four path middles
   cross the rectangles, and the four arcs run in the annulus. Each node of a run is off the cuts,
   since the paths of `D_l` lie strictly between the paths `a*` and `b*` of the chords and the
   arcs of `D_l` lie strictly inside the cycle of the extra level. So each cell crossed is kept.
4. *The traces.* Trace each `D_l` through the cells of `X` and close it up, as for a crosscap.
5. *Sides*. Each trace crosses the eight seams once each, in the order of the
   pieces, and for `l < l'` the trace of `l'` meets each seam beyond the trace of `l`.
6. *The order on the top trace.* The gap radial paths meet `D_{3n+2}` only on its last part `arc4`,
   and there in gap order (`hG_trim`, `hG_order`). -/
def LetterHandleSphereStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin g → Path)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (ch : su.Chords) (X : ch.PieceRing),
  ∃ sph : BandSphere S.graph n,
    sph.M = X.toChordRing.toRing.fin.A ∧
    HEq sph.fOpen X.toChordRing.toRing.fo ∧
    HEq sph.fOut X.toChordRing.toRing.ft ∧
    sph.cells = X.toChordRing.cells ∧
    HEq sph.refs X.toChordRing.cellRefs ∧
    (∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) ∧
    sph.ports = su.openPorts ∧
    ∀ w : Fin g → ℕ,
      (∀ k, w k ∈ ((radG k).subpath 0 (su.cyc.fg k)).verts ∧
        w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
      (List.ofFn w).Sublist sph.topList

/-- **The closed insides of the traces of a handle** (Lemma 10.7). Take the restriction `su` of a
handle band, its chords `ch`, the cycle `X` of its eight pieces, and a traced sphere `sph` on the
child sphere of `X`, tied to it as in `LetterHandleSphereStatement`. Then:

* *enclose*: for `i < 3n`, the closed inside of level `i` lies in the inner graph of
  the cycle `C (g + i + 2)`, where `g = c + L + 1`;
* the society vertices miss the top closed inside;
* the middle paths `3n + 4, …, 4n + 3` of both families miss the top closed inside.

Sketch of a proof. As for a crosscap (`LetterCrossEncloseStatement`).

1. *enclose.* A flag on the opening side of `Γ_i` is joined to the opening face without crossing
   `Γ_i`. In the annulus this keeps it inside the cycle `C (g + i + 1)`, which `Γ_i` follows
   between the paths. In the rectangles every vertex is inside `C_g`.
2. *The society vertices and the middle paths.* They lie in the annulus away from the hole, or in a
   rectangle strictly between the paths of `D_{3n+2}`, so they are on the side of the outside face
   of the top trace. -/
def LetterHandleEncloseStatement : Prop :=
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
    (∀ (i : Fin (3 * n + 2)), i.1 < 3 * n →
      (∀ v ∈ sph.insideV i, v ∈ (T.ringInner hR arcChoice hN
        ⟨c + Wall.lemma106L p + 1 + i.1 + 2, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ sph.insideE i, e ∈ (T.ringInner hR arcChoice hN
        ⟨c + Wall.lemma106L p + 1 + i.1 + 2, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).edges) ∧
    (∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n)) ∧
    ∀ (φ : Fin 2) (t : Fin n), ∀ v ∈ (P_paths φ (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts,
      v ∉ sph.insideV (BandSphere.top n)

end

end MinorDecomp
