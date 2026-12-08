module

public import MinorDecomp.Nest.Lemma107LetterCrossRing
public import MinorDecomp.Nest.Lemma107BandData
import MinorDecomp.Wram.FastArithHook

/-!
# The gap radial paths of a crosscap band, as a statement

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) uses each chosen
gap radial path down to its first opening node on `C_g`. Its part from the last node of `D_{3n+2}`
to that node is the child radial path, and the part before is the leg.

`BandSphereData` asks for these indices on each gap radial path and for their facts: the fields
`cut`, `join`, `enter`, `enter_le`, `join_lt_cut`, `cut_opening`, `contacts`, `ray_off`,
`enter_out`, `ray_cells`, `ray_orth`, `join_last`, `gap_order` and `leg_outside`. Here we state them
for a crosscap (`LetterCrossRaysStatement`), so that a separate proof can give them. The statement
depends on the traced sphere only through the fields of `BandSphere` and the facts that tie it to
the restricted graph: its map and cells are those of the cycle of pieces, its level cycles are those
of the restricted graph, and its opening nodes are the labels of the opening face.
-/

namespace MinorDecomp

@[expose] public section

/-- **The gap radial paths of a crosscap** (Lemma 10.7). Take the restriction
`su` of a crosscap family whose second gap holds the gap radial paths `P (gap 0 k)` (as
`letterCrossSetup_of_kind` gives it), its chords `ch` and cycle of pieces `X`, and a traced sphere
`sph` built on the child sphere of `X`. The sphere has the level cycles of the restricted graph and
the opening nodes `xR', G1, y1', Ls, x1', G2` backwards, `yR', Rs` backwards, the labels of the
opening face. Let `Z` be the deletions of the strip, pushed to `S`. Assume that on the outer graph
the nodes of the outer annulus are the nodes of `R` (`LetterCrossExtract.hM_out_node`). Then the gap
radial paths have the indices `cut`, `join` and `enter` with the facts that `BandSphereData` asks
for, with `g = c + L + 1` and the one sphere `sph`.

Sketch of a proof. Write `Q_k` for the gap radial path `P (gap 0 k)`, which is `radG2 k` of the
restricted graph.

1. *`cut`* is `su.cyc.fg2 k`, the first contact of `Q_k` with `Ω_g` (`hG2_trim`). It lies on
   `C_g`. It is a node of the second gap `G2`, since the contacts of the gap radial paths with `C_g`
   come after those of the `Y` radial paths and before those of the `X` radial paths
   (`ext.hcont_g`). Before it, `Q_k` is outside `C_g` and off `Ω_g`, so it misses the opening nodes:
   `G1`, `G2` and the corners are on `Ω_g`, and `Ls`, `Rs` are strictly inside `C_g`.
2. *`join`* is the last index before `cut` of a node of the rendition map on `C_{g+3n+2}`. The
   contact of `Q_k` with that cycle is one segment (orthogonality, `hP`), it is the contact of
   `Q_k` with `D_{3n+2}` (`hG2_trim`), and it holds a node, since a radial path meets a cycle at a
   node of the trace. On the annulus the nodes of the rendition map are those of the refined annulus
   (`letterAnnulus_props`). The node `Q_k[join]` lies on the kept side of the chord `W2` by
   `LetterChord.path_side`, as below, so it is a node of the child sphere. The later vertices of the
   segment are not nodes of either map.
3. *`enter`* may be taken equal to `join`. Then `enter_le` holds, and `enter_out` holds by its
   first case.
4. *`contacts`*: `Q_k` meets `D_i` only on the arc `arcW i`, and there exactly in its contact with
   the cycle `C_{g+1+i}` (`hG2_trim`, `hgap_miss`). Its contact with every cycle of level at most
   `3n + 2` comes before `cut`, since after `cut` the radial path is inside `C_g`.
5. *`ray_off`*: the deletions are strictly inside `C_g` (`ext.hZg_props`), and `Q_k` is outside
   up to `cut`. The other openings do not exist.
6. *`ray_cells`*: the edges of `Q_k` from `join` to `cut` are edges of the refined annulus outside
   `C_g`, so they lie in cells of the annulus. Read `Q_k` back from `cut`, a node of `G2` strictly
   inside the arc of the chord `W2`. Its trace through the cells (`traceSimplePath_in_cells`) is
   on the kept side of `W2` by `LetterChord.path_side`, since its later nodes miss the cut of `W2`
   (the cut is a part of `D_{3n+2}` with an arc of `Ω_g`, and `Q_k` meets `D_{3n+2}` only before
   `join`). So each cell of an edge has its faces on the kept side, and it is a cell of `X`.
7. *`ray_orth`*: the part of `Q_k` before `cut` is orthogonal to each `D_i` (`hG2_trim`), and so
   is its subpath from `join`, which still meets `D_i`.
8. *`gap_order`*: the first contacts of the gap radial paths with `D_i` lie on `arcW i` in gap order
   (`hG2_order`), and `arcW i` is a part of `D_i` (`hD_eq`, `gluePathsToCycle`), so they appear
   in order along `D_i`.
9. *`leg_outside`*: a visit of the leg to the closed inner graph of `C_{g+3n+1}` before `join`
   would force two visits to `C_{g+3n+1}` separated by the contact with `C_{g+3n+2}`, against
   orthogonality. -/
def LetterCrossRaysStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path), T.IsRays hR arcChoice hN hs P →
  ∀ (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K),
    (∀ o, StrictMono (gap o)) →
  ∀ {mP : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n),
    sph.M = X.toChordRing.toRing.fin.A →
    HEq sph.fOpen X.toChordRing.toRing.fo →
    HEq sph.fOut X.toChordRing.toRing.ft →
    sph.cells = X.toChordRing.cells →
    HEq sph.refs X.toChordRing.cellRefs →
    (∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) →
    sph.ports = [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++
      su.prep.inG2.reverse ++ [su.yR'] ++ su.Rs.reverse →
  ∀ (Z : Finset ℕ), (∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u) →
    (∀ v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts,
      su.ext.rc.M_out.IsNode v ↔ R.map.IsNode v) →
  ∃ (cut join enter : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ),
    (∀ o k, enter o k ≤ join o k) ∧
    (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
    (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
      (P (gap o k)).verts.getD (cut o k) 0 ∈
        (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
      ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .crosscap).openings,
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
