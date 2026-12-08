module

public import MinorDecomp.Nest.Lemma107LetterHandleSphere
import MinorDecomp.Wram.FastArithHook

/-!
# The input of the host of a handle band, and its gap radial paths, as statements

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
returns the ordinary part of the surface of a band, lists the outstanding graph, and uses each
chosen gap radial path down to its first opening node. For a handle the band is made of three
sources: the refined annulus outside `C_g` and the two refined rectangles inside it.

As for a crosscap (`Nest/Lemma107LetterInput.lean` and `Nest/Lemma107LetterRays.lean`), we take as
outstanding vertices (`Vout`) the vertices of `G - Z` in no source, together with the opening
nodes, and as outstanding edges (`Eout`) the edges between outstanding vertices that lie in no
cell of a source. We state that the restricted graph gives the input of the host
(`LetterHandleInputStatement`) and the facts on the gap radial paths (`LetterHandleRaysStatement`).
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

/-- A vertex of the refined annulus: a node of its map, or a vertex of one of its cells. -/
def InA (v : ℕ) : Prop :=
  su.msA.M'.toNodeMap.IsNode v ∨ ∃ c ∈ su.ext.rc.outerCells, v ∈ c.verts

/-- A vertex of the refined rectangle of family `φ`: a node of its map, or a vertex of one of its
cells. -/
def InR (φ : Fin 2) (v : ℕ) : Prop :=
  (su.msR φ).M'.toNodeMap.IsNode v ∨ ∃ c ∈ liftRectCells su.ext.rc (su.prep.rect φ), v ∈ c.verts

/-- **The outstanding vertices**: the vertices of `G - Z` in no source, and
the opening nodes. -/
def Vout : Set ℕ :=
  {v | v < S.graph.n ∧ v ∉ su.Zs ∧
    ((¬ su.InA v ∧ ¬ su.InR 0 v ∧ ¬ su.InR 1 v) ∨ v ∈ su.openPorts)}

/-- **The outstanding edges**: the edges between outstanding vertices that lie
in no cell of a source. -/
def Eout : Set ℕ :=
  {e | ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ su.Vout ∧
    (S.graph.edge ⟨e, h⟩).2 ∈ su.Vout ∧ (∀ c ∈ su.ext.rc.outerCells, e ∉ c.edges) ∧
    ∀ φ, ∀ c ∈ liftRectCells su.ext.rc (su.prep.rect φ), e ∉ c.edges}

end LetterHandleSetup

/-- **The input of the host of a handle** (Lemma 10.7).
Take the restriction `su` of a handle band, its chords `ch`, the cycle `X` of its eight pieces, and
a traced sphere `sph` on the child sphere of `X`, tied to it as in `LetterHandleSphereStatement`,
whose top closed inside misses the society vertices. Then:

* the data `LetterHandleHostInput` of the host hold, for the deletions `Zs` and the outstanding
  graph `Vout`, `Eout`;
* the outstanding graph lies in the inner graph of the cycle `C (g + 2)`, where `g = c + L + 1`;
* the middle paths `3n + 4, …, 4n + 3` of both families miss the outstanding vertices.

Sketch of a proof. It follows the crosscap (`LetterCrossInputStatement`), with three sources.

1. *The sources.* `Ma` is the refined annulus `su.msA` with the cells `su.ext.rc.outerCells`, its
   hole `fa` turned by the shift (`hole_labs`), and its outer face around the society vertices. `MA`
   and `MB` are the refined rectangles `su.msR 0` and `su.msR 1` with their lifted cells and caps
   (`cap_labs`). The corners and boundaries are those of `su.prep.rect φ`, and the gaps are
   `su.prep.inG1`, …, `su.prep.inG4` (`su.prep.hrot`).
2. *Shared vertices.* A vertex of the annulus and of a rectangle is on `Ω_g`, so on a boundary. The
   two rectangles are disjoint (`ext.hst_V`).
3. *The chords and the cycle* are those of `ch` and `X.toChordRing`, with
   `W1, S1 1, W4, S1 0, W3, S2 1, W2, S2 0` in the order of the cycle. Their ends and order come
   from `ends_pos` and `ends_order`.
4. *The outside face* reads the labels `b` and `inO` of the cycle (`hfs1`), which are the
   stretches of `letterHandleFt`. They miss the top cycle.
5. *The graph, the enclosure and the middle paths*, as for a crosscap. -/
def LetterHandleInputStatement : Prop :=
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
    Nonempty (LetterHandleHostInput S su.Zs su.Vout su.Eout sph) ∧
    ((∀ v ∈ su.Vout, v ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ su.Eout, e ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).edges) ∧
    ∀ (φ : Fin 2) (t : Fin n),
      ∀ v ∈ (P_paths φ (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts, v ∉ su.Vout

/-- **The gap radial paths of a handle** (Lemma 10.7). Take the restriction `su`
of a handle band whose gap radial paths are `P (gap 0 k)` (as `LetterHandleSetupStatement` gives
it), its chords `ch` and cycle of pieces `X`, and a traced sphere `sph` built on the child sphere of
`X`, with the level cycles of the restricted graph and the opening nodes `openPorts`. Let `Z` be the
deletions of the strips, pushed to `S`. Assume that on the outer graph the nodes of the outer
annulus are the nodes of `R` (`LetterHandleExtract.hM_out_node`). Then the gap radial paths have the
indices `cut`, `join` and `enter` with the facts that `BandSphereData` asks for, with
`g = c + L + 1` and the one sphere `sph`.

Sketch of a proof. It is the crosscap's (`LetterCrossRaysStatement`), with the gap `G4` and the
chord `W4` in place of the second gap and `W2`: the gap radial paths meet `Ω_g` in `G4` only
(`prep.hG_mem_inG4`), and they meet the level cycles only on the arcs `arc4`
(`cyc.hG_trim`, `cyc.hgap_miss`, `cyc.hG_order`). -/
def LetterHandleRaysStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path), T.IsRays hR arcChoice hN hs P →
  ∀ (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K),
    (∀ o, StrictMono (gap o)) →
  ∀ {mP : ℕ} (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n),
    sph.M = X.toChordRing.toRing.fin.A →
    HEq sph.fOpen X.toChordRing.toRing.fo →
    HEq sph.fOut X.toChordRing.toRing.ft →
    sph.cells = X.toChordRing.cells →
    HEq sph.refs X.toChordRing.cellRefs →
    (∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) →
    sph.ports = su.openPorts →
  ∀ (Z : Finset ℕ), (∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u) →
    (∀ v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts,
      su.ext.rc.M_out.IsNode v ↔ R.map.IsNode v) →
  ∃ (cut join enter : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → ℕ),
    (∀ o k, enter o k ≤ join o k) ∧
    (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
    (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
      (P (gap o k)).verts.getD (cut o k) 0 ∈
        (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
      ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .handle).openings,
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
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts)

end

end MinorDecomp
