module

public import MinorDecomp.Nest.Lemma107LetterHandleSphere
public import MinorDecomp.Nest.Lemma107LetterTraceCycle
import MinorDecomp.Wram.FastArithHook

/-!
# The parts of the traced sphere of a handle band, as statements

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the level cycles of a band
in the child sphere and reads the sides of their traces. For a crosscap this is done in
`Nest/Lemma107LetterCrossCov.lean` (`D_cov`), `Nest/Lemma107LetterCrossSides.lean` (`D_Ω_seg`,
`seg_inR` and `cross_sides`) and the files they use. For a handle we state the three parts that need
the most work, so that they can be proved apart:

* the level cycles run in the kept cells (`LetterHandleCovStatement`);
* the level cycles meet `Ω_g` only inside the seams of the cycle (`LetterHandleSegStatement`);
* the traces of the level cycles separate the opening from the outside, and are nested
  (`LetterHandleSidesStatement`).

The traced sphere follows from them (`letterHandleSphere_of`, in
`Nest/Lemma107LetterHandleSphereEx.lean`).
-/

namespace MinorDecomp

@[expose] public section

/-- **The level cycles of a handle run in the kept cells** (Lemma 10.7). Take the
restriction `su` of a handle band, its chords `ch` and the cycle `X` of its eight pieces. Then every
edge of a level cycle below the extra level lies in a cell of the child sphere: a cell of a source
kept by one of the eight cuts.

Sketch of a proof. It follows the crosscap (`Chords.D_cov`). The level cycle `D_l` uses the paths
`A = 2 + l` and `B = 8n - 3 - l` of both families, which lie outside the paths `a* < b*` of the
cuts. Its edges fall in eight groups: the four path middles in the rectangles, kept by `SA1`,
`SA2`, `SB1`, `SB2`, and the four stretches outside `C_g` (down a radial path, along an arc, up a
radial path), kept by `W1`, …, `W4`. Walk along each path from a restriction point
(`LetterChord.keptCell_walk`). The walk changes source only at points of `Ω_g` on the boundaries,
which are inner corners of the arcs of the cuts by the order of the radial paths on the boundaries.
-/
def LetterHandleCovStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin g → Path)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (ch : su.Chords) (X : ch.PieceRing) (i : Fin (3 * n + 3)), i.1 < 3 * n + 2 →
    ∀ e ∈ (su.cyc.D i).edges, ∃ t : Fin X.toChordRing.cells.length,
      e ∈ X.toChordRing.cells[t].edges

/-- **A level cycle of a handle meets `Ω_g` only inside the seams** (Lemma 10.7). Take the
restriction `su` of a handle band and its chords `ch`. A vertex of `Ω_g` on a level cycle below the
extra level is a label inside one of the eight seams of the cycle (`ch.labels.inR`).

Sketch of a proof. As for a crosscap (`D_Ω_seg`, `seg_inR`). The level cycle meets `Ω_g` only on
the radial paths of its four paths, from their first contact with `Ω_g` to their restriction points:
the path middles are inside `C_g` and off `Ω_g` but for their ends, and the arcs lie on a later
cycle. These contacts are inner nodes of the boundaries. By the order of the radial paths on the
boundaries (`X_order`, `Y_order`), the contacts of the path `A = 2 + l < a*` come before the ends of
the chords on the path `a*`, and those of `B = 8n - 3 - l > b*` after the ends on the path `b*`. So
they are inside a seam. -/
def LetterHandleSegStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin g → Path)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (ch : su.Chords) (i : Fin (3 * n + 3)), i.1 < 3 * n + 2 →
    ∀ v ∈ (su.cyc.D i).verts, v ∈ su.ext.rc.Ω_g → ∃ j, v ∈ ch.labels.inR j

/-- **The sides of the traces of a handle** (Lemma 10.7). Take the restriction `su` of a
handle band, its chords `ch`, the cycle `X` of its eight pieces, and a trace of each level cycle
below the extra level in the child sphere. Then no trace has the opening face and the outside
face on one side. For `l < l'`, the side of the trace of `l` with the opening face lies on the
side of the trace of `l'` with the opening face.

Sketch of a proof. As for a crosscap (`cross_sides`), by `LetterRingData.ring_levels_rev` with
eight seams. Each trace crosses each seam once, in the order of the pieces: the run of the level
cycle on a seam holds the nodes of the level cycle inside that seam, and the edges just before
and after the run lie in kept cells of the two pieces next to the seam. No trace reads a corner.
The trace of `l'` meets a seam beyond the trace of `l`, since its path `A` is further out. -/
def LetterHandleSidesStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin g → Path)
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (ch : su.Chords) (X : ch.PieceRing)
    (Γ : Fin (3 * n + 2) → List (Fin X.toChordRing.toRing.fin.A.F)),
    (∀ l : Fin (3 * n + 2), LetterTraceProps S.graph X.toChordRing.toRing.fin.A
      X.toChordRing.cells X.toChordRing.cellRefs (su.cyc.D ⟨l.1, by wr_omega⟩) (Γ l)) →
    (∀ l, ¬ X.toChordRing.toRing.fin.A.SameFaceSide (Γ l) X.toChordRing.toRing.fo
      X.toChordRing.toRing.ft) ∧
    ∀ l l', l < l' → ∀ z,
      X.toChordRing.toRing.fin.A.SameFaceSide (Γ l) z X.toChordRing.toRing.fo →
      X.toChordRing.toRing.fin.A.SameFaceSide (Γ l') z X.toChordRing.toRing.fo

end

end MinorDecomp
