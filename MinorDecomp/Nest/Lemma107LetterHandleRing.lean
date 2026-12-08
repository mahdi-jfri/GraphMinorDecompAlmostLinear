module

public import MinorDecomp.Nest.Lemma107LetterHandleLabels
public import MinorDecomp.Nest.Lemma107LetterHandleHost
import MinorDecomp.Wram.FastArithHook

/-!
# The cycle of the eight pieces of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into pieces around the opening. For a handle there are eight, and we put them in a
`LetterChordRing 8` (`LetterHandleSetup.Chords.PieceRing`): the prism over an octagon with the
labels of `Chords.labels`, the eight chords `W1, SB1, W4, SA1, W3, SB2, W2, SA2`, and the cells of
the annulus and of the two rectangles. This is the crosscap's `PieceRing` with eight pieces. Its
existence is `Chords.pieceRing_exists` in `Nest/Lemma107LetterHandleRingEx.lean`.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  {su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG}

namespace Chords

variable (ch : su.Chords)

/-- The eight chords, as a function on the places of the cycle. -/
abbrev handleCh := letterHandleCh ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)

/-- **The cycle of the eight pieces of a handle band**: the prism with the labels of
`Chords.labels`, and a flag of the sealing face of each piece, with the facts that
`LetterChordRing` needs. -/
structure PieceRing where
  B : NodeMap
  fs : Fin 10 → Fin B.F
  g : (i : Fin 8) → Fin (ch.handleCh i).piece.F
  hB : B.IsValid
  hBχ : B.eulerChar = 2
  hfs_simple : ∀ i, B.IsSimpleFace (fs i)
  hfs_ne : ∀ i j, B.SameFace (fs i) (fs j) → i = j
  hfs_cover : ∀ z, ∃ i, B.SameFace (fs i) z
  hB_lab : ∀ z, ∃ v, B.lab z = some v
  hg_simple : ∀ i, (ch.handleCh i).piece.IsSimpleFace (g i)
  hg_labs : ∀ i : Fin 8,
    (ch.handleCh i).piece.faceLabs (g i) = B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩)
  hnodesB : ∀ (i : Fin 8) v, B.IsNode v → (ch.handleCh i).piece.IsNode v →
    some v ∈ B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩)
  hnodesP : ∀ (i i' : Fin 8) v, i ≠ i' → (ch.handleCh i).piece.IsNode v →
    (ch.handleCh i').piece.IsNode v → some v ∈ B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩)
  hOT : ∀ a, B.SameFace (fs 0) a → ¬ B.SameFace (fs 1) (B.t2 a)
  hg_bdry : ∀ i, (ch.handleCh i).piece.SameFace (g i) (ch.handleCh i).bdry
  hB_node : ∀ v, B.IsNode v ↔ v ∈ ch.labels.all
  hfs0 : B.faceLabs (fs 0) = ([ch.labels.a 0] ++ ch.labels.inI 0 ++ [ch.labels.a 1] ++
    ch.labels.inI 1 ++ [ch.labels.a 2] ++ ch.labels.inI 2 ++ [ch.labels.a 3] ++
    ch.labels.inI 3 ++ [ch.labels.a 4] ++ ch.labels.inI 4 ++ [ch.labels.a 5] ++
    ch.labels.inI 5 ++ [ch.labels.a 6] ++ ch.labels.inI 6 ++ [ch.labels.a 7] ++
    ch.labels.inI 7).map some
  hfs1 : B.faceLabs (fs 1) = ([ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++
    ch.labels.inO 1 ++ [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++
    ch.labels.inO 3 ++ [ch.labels.b 4] ++ ch.labels.inO 4 ++ [ch.labels.b 5] ++
    ch.labels.inO 5 ++ [ch.labels.b 6] ++ ch.labels.inO 6 ++ [ch.labels.b 7] ++
    ch.labels.inO 7).map some
  hquad : ∀ i : Fin 8, B.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) = (ch.labels.quad i).map some

variable {ch} in
/-- The cycle of the eight pieces as a `LetterChordRing`: the sources are the refined annulus and
the refined rectangles of `B` and `A`, in the pattern `letterHandle8`, with their cells. -/
def PieceRing.toChordRing (X : ch.PieceRing) : LetterChordRing 8 where
  B := X.B
  fs := X.fs
  Ms := letterHandle8 su.msA.M'.toNodeMap (su.msR 0).M'.toNodeMap (su.msR 1).M'.toNodeMap
  f := letterHandleF su.fa (su.fr 0) (su.fr 1)
  Ω := letterHandle8 su.Ωc (su.Λ 0) (su.Λ 1)
  ch := ch.handleCh
  g := X.g
  hB := X.hB
  hBχ := X.hBχ
  hfs_simple := X.hfs_simple
  hfs_ne := X.hfs_ne
  hfs_cover := X.hfs_cover
  hB_lab := X.hB_lab
  hg_simple := X.hg_simple
  hg_labs := X.hg_labs
  hnodesB := X.hnodesB
  hnodesP := X.hnodesP
  hOT := X.hOT
  hg_bdry := X.hg_bdry
  cs := letterHandle8 su.ext.rc.outerCells (liftRectCells su.ext.rc (su.prep.rect 0))
    (liftRectCells su.ext.rc (su.prep.rect 1))
  refs := letterHandleRefs su.msA.refs (su.msR 0).refs (su.msR 1).refs

end Chords

end LetterHandleSetup

end

end MinorDecomp
